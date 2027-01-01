# Self-hosted native: a function without a return type that ends in a call returns nothing

- Status: closed. Severity: P1. Date: 2026-12-30.
- Related: `native_untyped_return_fn_drops_tail_value_2026-09-13`,
  `native_undeclared_return_tuple_shifted_2026-12-24`

## Program

```simple
struct Doc:
    a: i64
    b: i64

fn mk():
    Doc(a: 7, b: 9)

fn use_doc(d: Doc) -> i64:
    d.b

fn main():
    print "{use_doc(mk())}"
```

The interpreter prints 9. The LLVM IR of release `b075b1efd4d` has
`define void @mk`, which frees the record, and then `use_doc(ptr null)`.
Nothing is reported.

| Use of the result, all in one module | Release tip |
| --- | --- |
| argument, also through `val d = mk()` | null, silent |
| `return mk()` from a function with `-> Doc`, list element | null or 0, silent |
| `val d: Doc = mk()` then `d.b` | reads an undefined pointer, silent |
| `mk().b`, `val d = mk()` then `d.b` | build error E-FIELD-UNKNOWN-RECEIVER since `cc9f1b67585` |

The same holds when the last expression is a call of another function or a method
(`"x".trim()`), or an `if` with such arms. An imported function was not tried.

## What is meant

The type is inferred. `doc/07_guide/language/type_system.md`, "Function Return
Inference", says so, and so does the owner decision of 2026-11-06 in the first
related record: infer from the last expression; if that is not possible return
`Any` with W-RET-INFER-001, never a silent Unit. `coding_style.md` ("No return
type = void") shows a function that ends in `print`, which fits inference.

## Cause

`tail_value_return_type_v1` in
`src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl` returns no
type for a call, a method call, `if` and `match`, because they may be procedures.
`infer_untyped_return_type` then uses Unit. A constructor is a call there.

## Repair

Not a small change: the return type of the called function is needed before its
body is lowered, for imported functions too, and Unit must stay for a real
procedure. A constructor of a record of the same module could be typed alone.
Until then write the return type. As a guard, using the value of a function whose
type is Unit should be a build error.

### Done, 2026-12-30

The owner decided that `fn a(): b()` returns what `b` returns; the text is in the
first related record, "Decision (2026-12-30)". The compiler now finds the type
of a call, a method call, `if` and `match` at the end of a function when the
module surfaces are frozen, across modules. Where no type can be found, using the
value is the build error `[E-RET-INFER-002]`. The uses as an argument, in a `val`,
in a `return` and with a field are covered by
`test/01_unit/compiler/50.mir/undeclared_record_return_spec.spl`, calls by
`test/01_unit/compiler/50.mir/undeclared_call_return_spec.spl`.

`stage2_typed_lambda_abi_diagnostic.spl` and
`stage2_inferred_word_callback_diagnostic.spl` in `src/compiler/bootstrap_admission/`
use the value of `fn invoke_word(callback, value): callback(value)`. Nothing
changes for them: a function that calls a parameter without a type returns `Any`
in its own module, as before, and both lower without E-RET-INFER-002. An importer
of such a function gets the error. Neither program was built.

Two more points of the review. The type that this pass publishes for a function
belongs to the module that declares it, not to the module that publishes it; the
pass now asks its own answer first, so `fn mid(): mk()` before or after
`fn top(): mid()` gives the same (before, `top` was an unknown when the record's
module was not imported). `native_prelower_object_key.spl` (opt-in cache) keyed a
dependency by its headers; a dependency with a function that states no return
type is now keyed by its whole source, because an edit of the body can change the
type that a consumer reads.

The driver names a module by its path, the surface registry by its name. The
first version looked for its own row by the path, found none, and left the
declaring module at `()` while importers read the inferred type. The specs passed
the module name and did not show it. `lowered_surface_index` answers for both;
`test/01_unit/compiler/driver/undeclared_return_driver_route_spec.spl` runs the
driver's own steps on files and compares both sides in the MIR.

Still open: a function that really returns nothing, used as an operand
(`fn a(n: i64): val _x = n`, then `a(n) * 2`), is built without a message.
W-UNIT-VALUE-USED does not look at operands.

## Not shown

Read from LLVM IR; not run with a self-hosted compiler. That this explains the
failures in simple-ide and simple-caret-suite is likely but was not checked there.

## Two versions, one kept (2026-12-30)

PR #22377 landed an inference inside the lowering of the declaring module, at the
same time as the one above. The module surface, which importers read, stayed
empty. Types in the MIR after the driver, defined / used by an importer:

| function without a return type | before #22377 | #22377 | now |
| --- | --- | --- | --- |
| method ending in a call, f64 | Unit / I64 | F64 / I64 | F64 / F64 |
| function ending in a record constructor | Struct / I64 | Struct / I64 | Struct / Struct |
| call of an imported function without a return type | Unit / Unit | Unit / Unit | F64 / F64 |
| function ending in a call, f64 | Unit / Unit | F64 / F64 | F64 / F64 |

With i64 nothing shows: an unknown type is I64 at the call. The surface pass is
the only one now. Kept from #22377: a `match` gives a value only when its arms
take every value (all variants of an enum count), an early bare `return`, a name
bound in a branch, and `main` stay without a type. A module lowered without a
surface registry gets a surface of its own.

A module summary (`tldr-summary-v1.12`) keeps the body of an `impl` member
without a return type; before, a stub with `pass` told importers that it returns
nothing. 56 of 1,067 modules of the compiler have such members.

## Resolution of PR #22377 (2026-12-30), replaced by the above


Under the 2026-12-30 owner decision, `tail_value_return_type_v1` in
`src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl` now performs
full tail-call return inference (guarded by `not self.ambient_bootstrap_enabled()`
and `not tail_has_bare_return_prefix_v1(...)`):

- Same-module non-generic declared-return functions (`#local_fn_ret#<name>`),
  own-module and imported non-generic struct/class constructors, and imported
  functions (`SymbolKind.Function` with `HirTypeKind.Function(_, ret, _)`).
- Method call tails on unambiguous builtin `text` / array / slice / dict methods
  and prescanned non-generic same-module class/struct/enum/impl methods
  (prescanned in `module_declarations_bootstrap.spl` before the `fn_keys` loop).
- `if`/`else` and exhaustive `match` tails whose arms all agree on the same
  concrete non-Unit type (including call/method arms), while `if` without
  `else`, Unit callees/mutators, disagreeing arms, and bodies with any early
  bare `return` remain `Unit`.
- A method that a trait names without a result stays Unit, wherever the class writes
  it: `impl Trait for T`, `class T with Trait`, or a plain `impl T` that overrides a
  default. Inferring it made `me put(x): self.add(x)` (`add` returns bool) an error,
  `incompatible native trait object signature`.
  After the merge of both (2026-12-30) the module surfaces hold this rule: when every
  module is known, each method without `->` is marked with what the traits of its
  owner state. Module and importer read the same
  one, also when the trait is in a third module (`undeclared_return_driver_route_spec.spl`).
- An untyped `main` stays Unit: it is the program entry, and the type of its tail
  call would turn that call's value into the exit code.

Closed (Wave 6A-7, 2026-12-30, `linux-x86_64`): verified natively end-to-end on fresh Stage-2 `S2_V3` (`be92862981`, sha256 `5d36def09131bb7b267ec8e75f3e39c2e267f69724b26095f232f9d55ec8365f`) across S1a multi-module tail-call inference (`BUILD_RC=0`, `RUN_RC=0`, 0 `W-UNIT-VALUE-USED`), S1b `if`-without-`else` negative check (`W-UNIT-VALUE-USED count=1`), and S1c trait-method tail probe (`impl Sink for Buf: me put(x: i64): self.add(x)`, `BUILD_RC=0`, `RUN_RC=0`, `len=2 first=10 second=20`), plus `SEED` unit specs `undeclared_return_call_tail_spec.spl` (19/19) and `untyped_tail_return_infer_spec.spl` (21/21). Evidence: `doc/08_tracking/evidence/wave6a7_s2v3_tier_a1_2026-12-30.md`.

`test/01_unit/compiler/50.mir/unit_function_value_use_spec.spl` failed 9 of 15
after #22377: its `fn mk(): typed()` was the function that returns nothing, and
since the owner's decision it returns i64, so W-UNIT-VALUE-USED is right to be
silent. The fixture is a procedure now (`val _n = typed()`); what is expected is
unchanged.

## 2026-12-31: a value that is not known is never nothing

A review of the search over modules found 31 programs that were right before it:
a function that ends in a call of a second function without `->` returned nothing
when the second one ended in an operation, an element, a literal, `??`, a method, or
had a `return`. Now:

1. `module_surface_publish_tail_returns_v1` also types those ends, `Self` and
   aliases, through chains in any order and over modules.
2. Where it has no answer, the inference inside the module (#22377) answers as before.
3. Where neither has one, a use of the value is E-RET-INFER-002, for a method and
   inside a text too. A function that leads
   back to itself has the type of its other branches when the branches with the
   call then give the same; else it belongs here.

Not typed over modules, so they need `->` at a boundary: narrow integers, mixed
operands, slices, elements of a text, comprehensions, and functions with a parameter
without a type. Programs: `test/01_unit/compiler/50.mir/undeclared_return_programs_spec.spl` and
`undeclared_return_names_spec.spl` beside it.
