# An integer into an f64 enum payload: refused natively, kept as an integer on the interpreter

**Status:** FIXED (P2, 2026-12-27, wave4c) — verified resolved on both pure-Simple HIR interpreter and native LLVM (originally landed with `int_into_float_slot_open_forms_2026-12-24` item e in `c7a0f17285`). Verified on both lanes via `test/01_unit/compiler/mir/native_int_into_f64_enum_payload_repro_spec.spl` and `test/01_unit/compiler/mir/native_int_into_f64_enum_payload_prevention_spec.spl`.

enum E: F(f64) with E.F(m) for an i64 m, and an enum payload array of f64 built from integers: native code stops the build with mir: enum payload array element type mismatch (loud); the self-hosted interpreter keeps the integer, so a later v / 2 is an integer division (silent, 10 for 15). Every other declared f32 / f64 slot converts an integer since 1dd0b81e193 (owner 2026-11-13: int to float is allowed on every backend). Expected: the enum payload is a slot like the others.

## Evidence

2026-12-24: probe ~/.cache/c21f/values4-keep/f32int/e_enum.spl on 775eb713a14: interpreter 10, native refused; af818 review 126 confirms E.F(m) refused natively on base and tip. Also listed in int_into_float_slot_open_forms_2026-12-24.
