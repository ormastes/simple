# Native: `g += 1` on a module `var g: i64? = 5` does not build

**Status:** fixed (2026-12-27, wave4c) — `lower_assign_var` in `src/compiler/50.mir/mir_lowering_stmts.spl` now opens optional module globals via `lower_optional_compound_v1` and re-wraps via `ensure_option_handle` before `StoreGlobal`. Verified natively via `test/01_unit/compiler/mir/native_compound_on_module_optional_repro_spec.spl` and `test/01_unit/compiler/mir/native_compound_on_module_optional_prevention_spec.spl`.
**Severity:** P2
**Found:** 2026-12-25

clang stops with an error on the generated IR; the interpreter gives 6.

```simple
var g: i64? = 5
fn main():
    g += 1
    print "{g ?? -1}"
```

```text
interpreter: 6
native: 1 error generated.
```

Measured 2026-12-25 on 36dbf25f7f3, on 7d716533f47 and on their merge. A local, a field and an element of type `T?` work.
