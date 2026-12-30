# Native: the payload of a generic enum has no fixed form inside a generic function

**Status:** FIXED (2026-12-27, wave2d2) — encoded concrete scalar `Result<T, E>` and generic user enum (`Hold<T>`) payloads at the erased generic call boundary (`encode_erased_scalar_result_arg_v1`, `encode_erased_generic_enum_arg_v1` in `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`), marked matched bare-`T` payload bindings as `runtime_value_locals`, and tracked scalar `T` bindings from Result/generic-enum args in `remember_erased_scalar_call_result`. Verified natively via `test/01_unit/compiler/mir/native_generic_enum_payload_returned_repro_spec.spl` and `test/01_unit/compiler/mir/native_generic_enum_payload_returned_prevention_spec.spl`.
**Date:** 2026-12-23

A `T` bound in `match` from the payload of an enum is the plain word, because the constructor stores a scalar plain. Every other `T`
in a free generic function is a tagged word. The return and the operators cannot tell the two apart.

| Shape | Native | Interpreter |
| --- | --- | --- |
| `fn res_ok<T, E>(r: Result<T, E>) -> T`, arm `Ok(x): x`, called with `Ok(72)` | 9 | 72 |
| the same with `Ok(2.5)` | 576601489791778816 | 2.5 |
| `fn hold_or<T>(h: Hold<T>, d: T) -> T`, arm `Full(x): x`, with 2.5 | 4612811918334230528 | 2.5 |
| `match Wrap.W(Hold.Full(2.5))` down to `Full(v): v` as the return of an f64 function | 4612811918334230528.0 | 2.5 |
| arm `Full(x): x + x` with 8 | 2 | 16 |

Integers through `hold_or`, options, texts and records are right (`test/fixtures/compiler/array_element_reads/generic_payloads.spl`).

Measured on 3b44dd8cf2f and c9f2699d731 (release; the last row only on the first) and on `work/rel100-list-any-consumers-c21f`: the same values. The modules were
lowered by the interpreted compiler and linked with the C runtime; a `native-build` of these shapes was not run.

A repair has to choose one form where the payload is bound (box it there when the function is generic) and use it for the return,
the operators and `match`. Adding a decode at a consumer breaks the shapes that are right today.
