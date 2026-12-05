# HIR interpreter: `x = x + <identifier>` fails as `unresolved method call: merge`

Status: fixed on `work/hir-interp-merge-20261201` (base `release/1.0.0`).

## Symptom (measured 2026-12-01)

The pure-Simple full CLI `run` (HIR interpreter,
`src/compiler/70.backend/backend/interpreter*.spl`) failed on

```
var u = 0
val k = 2
u = u + k
```

with `unresolved method call: merge (receiver kind i64)`. `u = u + 5`,
`val c = a + b` and `u += i` worked.

## Cause

`src/compiler/10.frontend/desugar/collection_desugar.spl` Pattern B rewrote
`x = x + y` into `x.merge(y)` whenever `y` is not a literal/unary/binary shape
(`is_definite_scalar_addend`). The desugar has no types. MIR's
`lower_unresolved_array_merge` classifies the receiver (text concat, scalar
add, array extend), but the HIR interpreter had no `merge` arm at all — not
even for arrays — and fell through to the unresolved-method error.

The desugar was also unsound for user types, in every backend:

- Pattern B: for a class with both `__add__` and a `merge` method,
  `a = a + b` called the user `merge` and dropped its result (measured in the
  HIR interpreter: `int:1` instead of `int:3`; MIR called `V.merge`, never
  `V.__add__`). A class with only `__add__` reached MIR's array arm, which
  handed the record pointer to `rt_array_extend_i64`.
- Pattern E: `r = r.merge(o)` dropped the assignment, which discards the
  result of any value-returning `merge` (e.g. `ValidationResult.merge` at
  `src/compiler/35.semantics/macro_validation.spl:94,99`, `Span.merge`).

## Fix

- Pattern B emits the compiler-reserved `x.__plus_merge__(y)`, which no user
  type defines, so it always reaches the backends' Unresolved arm.
- MIR `lower_desugared_plus_merge_v1` (method_calls_literals.spl): array,
  text and scalar receivers keep the exact `lower_unresolved_array_merge`
  lowering; a record receiver (classified as binary `+` classifies it) lowers
  the original `x + y` through the ordinary binary path (user `__add__`) and
  stores it back.
- HIR interpreter `eval_desugared_plus_merge` (interpreter_control.spl):
  `+` via `eval_binop(Add)` (int/float widening, text, array concat) or the
  receiver type's `__add__` for Object/Struct, then `store_place` (variable,
  field, index). Also serves a user-written array `xs.merge(ys)`. Checked
  before the builtin-method argument array is built: no extra allocation.
- Pattern E no longer drops the assignment around `merge` (only `push`).
- `__plus_merge__` is added wherever `merge` counts as mutating:
  `is_mutating_method` (MIR field write-back), E1048
  `safety_iter_mutating_methods`, param-effects `_is_mutating_builtin`.

## Specs

- Reproducer: `test/01_unit/compiler/backend/interpreter_backend_desugared_merge_spec.spl`
  (source -> pure-Simple frontend incl. collection_desugar -> HIR interpreter).
  Base: 12/14 fail with the exact `unresolved method call: merge` text (and
  `int:1` for the two user-merge cases); fixed: 14/14.
- Generalization: `test/01_unit/compiler/mir/desugared_plus_merge_record_lowering_spec.spl`
  (source -> MIR -> LLVM text). Base: the `__add__` case fails; fixed: 5/5.

## Known gaps (not changed here)

- Plain `val c = a + b` on a class is not supported by the HIR interpreter's
  `eval_binop` (no `__add__` dispatch); only the desugared form is.
- `d = d + other_dict`: no `+` for dicts in either backend (MIR would hand it
  to `rt_array_extend_i64`); the interpreter reports `invalid operands for +`.
- `test/01_unit/compiler/mir/scalar_compound_reassign_not_array_merge_spec.spl`
  "still routes genuine array reassignment..." fails identically on the base.

## Related, untriaged: `invalid operands for <=` in `app.test_runner_new.test_db_lane_main`

Not explained by this gap: a desugared `merge` failed hard with
`unresolved method call`, it never produced a wrong operand. The HIR
interpreter's `LtEq` arm (`interpreter_binop.spl` ~216-241) accepts only
Int/Float/String pairs, so the failing operand is another `Value` kind —
most likely `Char`, `Nil`/`Option`, or `Bool`. The exact `<=` site in the
lane's transitive imports was not located (needs a P4-binary run).

## Bootstrap-safety follow-up (2026-12-01)

The MIR record branch first sent every record receiver through binary `+`,
which refuses a record without `__add__` ("operator overload for struct").
It now takes that path only when the receiver's owner has a dispatchable
`__add__` (the same present/non-ambiguous test binary `+` uses); a record
without one, or an erased `T`, keeps the previous lowering. Spec case
"does not turn into an operator-overload refusal": red at `4f30f5e7545`,
green now.

Static scan (diagnostic; perl over `src/compiler`, `src/lib`, `src/app`,
`src/os`, mirroring Pattern B's shape gate and `exprs_refer_same`):

- 9,749 Pattern B sites. Declared-type classification: 6,509 primitive,
  299 array, the rest resolved by initializer or field declaration.
- No type in those trees defines `__add__`, explicitly or via `newtype`
  (0 `newtype` declarations), so the new binary path is never taken while
  compiling `src/`.
- Types defining a 1-arg `merge` (Span, SdnSpan, Rect2, ValidationResult,
  CompilabilityStatus, TypeInferenceConfig, SymbolUsage[Result],
  Persistent{Map,SortedMap,Dict}, ...): 0 Pattern B sites have such a
  receiver (286 name-collision suspects were all text/int: `LB()` text
  builders, pbkdf2 words, an int list element).
- Native IR for `arr = arr + x` (x: `[i64]`) is identical before and after:
  `call i8 @rt_array_extend_i64(ptr %l13, ptr %l1, i64 %l14)`.
