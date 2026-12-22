# match_nil_subpattern_requires_declared_optional_slot

Status: closed.

Symptom: enum match: nil sub-pattern requires a declared optional payload slot (plugins/backend_lean/lean_mir_translate.spl Ok(nil) arms).

Workaround (tagged `@workaround bug=match_nil_subpattern_requires_declared_optional_slot_2026-10-24`): case Ok(_) after Ok(Some(code)) (src/plugins/backend_lean/lean_mir_translate.spl).

Root fix location: src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl: accept nil sub-pattern when payload type is T? of generic Result.

## Triage 2026-11-04 (MIR slice B)
Root fix is on origin/release/1.0.0: 606bf9986ac (nil patterns for proven optional enum payloads) and 17f3f27959e (`Ok(nil)` over `Result<T?,E>` proves its Optional slot from the subject type); `nil_optional_slot` in `switch_operators_calls.spl` (~3396-3420).

## Verification & Closure 2026-12-22 (Wave 3 Lane 2 — `rc.78` aarch64)

- **Status:** `closed` (`50443f58acfe9fff11511b85e9c9c97757aa3ae1`).
- **Workaround retired:** `src/plugins/backend_lean/lean_mir_translate.spl:93-102` already uses `case Ok(None): pass` (no `case Ok(_)` workaround remains).
- **Native `rc.78` ARM64 Cranelift ELF probe** (`--format=native --backend=cranelift`, `rc.78` sha256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`, `b00_f.spl` with `Res.Ok(None)` constructor and `case Ok(nil):` arm): `PASS dictvalues`, `PASS dictelem`, `PASS ifstruct`, `PASS oknil`, exit `0`.
- **Interpreter specs** (local seed `8fa24ec3f70f...`): `match_nil_subpattern_optional_slot_spec.spl` `1/1` PASS, `match_nil_subpattern_i64_result_prevention_spec.spl` `2/2` PASS.
- **Evidence:** `doc/08_tracking/evidence/vp_close_wave3_lane2_2026-12-22.md`.
