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

## Not shown

Read from LLVM IR; not run with a self-hosted compiler. That this explains the
failures in simple-ide and simple-caret-suite is likely but was not checked there.

## Resolution (2026-12-30)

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
- An untyped `main` stays Unit: it is the program entry, and the type of its tail
  call would turn that call's value into the exit code.

Closed (Wave 6A-7, 2026-12-30, `linux-x86_64`): verified natively end-to-end on fresh Stage-2 `S2_V3` (`be92862981`, sha256 `5d36def09131bb7b267ec8e75f3e39c2e267f69724b26095f232f9d55ec8365f`) across S1a multi-module tail-call inference (`BUILD_RC=0`, `RUN_RC=0`, 0 `W-UNIT-VALUE-USED`), S1b `if`-without-`else` negative check (`W-UNIT-VALUE-USED count=1`), and S1c trait-method tail probe (`impl Sink for Buf: me put(x: i64): self.add(x)`, `BUILD_RC=0`, `RUN_RC=0`, `len=2 first=10 second=20`), plus `SEED` unit specs `undeclared_return_call_tail_spec.spl` (19/19) and `untyped_tail_return_infer_spec.spl` (21/21). Evidence: `doc/08_tracking/evidence/wave6a7_s2v3_tier_a1_2026-12-30.md`.
