# Compiled lanes: `i += k` with an untyped `k` adds the tagged word

Status: FIXED 2026-12-09, P1 (db row `BUG-COMPILED-COMPOUND-ADD-ASSIGN-UNTYPED-RHS-TAGGED-20261209`).
The same desugar fix also landed upstream in `e9065b77679` (inline predicate);
this branch replaces it with the shared `numeric_op_any_right_is_any`.
Found 2026-12-09 by the index-source probe for
`llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md`.

```simple
fn u_addassign(ts: [text], k) -> text:
    var i = 1
    i += k
    ts.get(i) ?? "<none>"
# u_addassign(ts, 7): interpreter e8; JIT, Cranelift native, LLVM native <none>
```

`i` is typed i64 from `1`, but `k` is an untyped parameter that holds a
TAGGED word. This was wrong on release/1.0.0 `f49dc387f90` as well.

Measured on `5cb28930357` (all three compiled lanes identical, the
interpreter right): `+=`, `-=`, `*=`, `/=`, `%=` on a local all wrong; a
field (`c.n += k`) and an array element (`xs[0] += k`) wrong (64 for 8);
`s += k` three times in a loop gave 1752 for 9. The written-out
`i = i + k` and the plain `1 + k` were right.

## Root cause

HIR desugars `x op= v` to `x = x op v` (`hir/lower/stmt_lowering.rs`) and
typed the synthesized `x op v` as the slot, `x`'s type. With an `any` right
operand the MIR computes that op through `rt_any_add` and friends (a numeric
left side is boxed first), so the value is TAGGED; the written-out form is
typed `any` by `lower_binary` for exactly this reason. Typed `i64`, the
store into the raw slot saw a raw value and skipped the decode
(`unbox_scalar_for_raw_slot` gates on the value's HIR type), so the tagged
sum was stored.

## Fix

The desugar types `x op v` as `lower_binary` does: `any` when `x` is a
numeric scalar and `v` is `any` (shared predicate
`Lowerer::numeric_op_any_right_is_any`). The local, field and element stores
then decode the result from the HIR type.

## Remaining

- `x += k` with `x: f64` is right on the interpreter, JIT and Cranelift
  native after the fix, and still wrong on LLVM native (garbage float). The
  written-out `x = x + k` and the plain `1.5 + k` give the same LLVM garbage
  at base and after (measured 2026-12-09, `fn f(k) -> f64`), so this is the
  LLVM float decode of an `rt_any_add` result, not this desugar.

Regression tests: `mir/lower/tests/erased_receiver_owner_dispatch.rs`
(`compound_assign_decodes_an_untyped_rhs_result`),
`tests/seed_jit_untyped_assign_class_get.rs`,
`test/01_unit/bugs/untyped_assign_class_get_spec.spl`
(probe `src/app/test/untyped_assign_class_get_probe.spl`).
