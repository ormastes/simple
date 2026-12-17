# typecheck_accepts_fn_value_for_text_param_2026-11-06

- Bug ID: `typecheck_accepts_fn_value_for_text_param_2026-11-06`
- Status: fix-implemented-verification-pending
- Priority: P2
- Canonical record: [doc/08_tracking/bug/bug_db.sdn](bug_db.sdn) (exact ID `typecheck_accepts_fn_value_for_text_param_2026-11-06`).
- Source: [src/compiler/80.driver/hir_typecheck_consumer_v1.spl](../../../src/compiler/80.driver/hir_typecheck_consumer_v1.spl); historical source line `1`.
- Existing cited test: [test/01_unit/compiler/type_infer/fn_value_into_data_slot_receipt_spec.spl](../../../test/01_unit/compiler/type_infer/fn_value_into_data_slot_receipt_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-14 rc-p34-w8-lane1 (driver gate implemented, verification pending RC rebuild)

- Wired Advisory-safe `collect_module_fn_value_receipt_v1` (`src/compiler/80.driver/hir_typecheck_consumer_v1.spl`), `run_fn_value_typecheck_gate_pass` / `collect_streaming_module_typecheck_receipt_v1` (`src/compiler/80.driver/driver_hir_pipeline_passes.spl`), and `driver_streaming_typecheck_receipt_scoped_v1` across both non-streaming Advisory compiles and all three streaming HIR lanes (`src/compiler/80.driver/driver_hir_pipeline_lowering.spl`).
- Verified (`--mode=interpreter`): `fn_value_into_data_slot_receipt_spec.spl` (`11/11` PASS), `fn_value_into_scalar_and_composite_param_prevention_spec.spl` (`5/5` PASS), and `typecheck_fn_value_default_compile_gate_spec.spl` (`3/3` PASS).
- Kept `fix-implemented-verification-pending` because `rc-74` predates these new `80.driver` changes.

## 2026-12-14 rc-74 verification check (Wave 7 Lane 2)

- Fix commits `3f8089ae72a` (`E-TYPE-FN-VALUE`) and `45fb958533` are in `rc-74` (`da3618d33f`); `af2b141828` only adds `E-OPTION-ARG` handling and does not affect `E-TYPE-FN-VALUE`.
- Only 1 mention in `src/` (`src/compiler/80.driver/hir_typecheck_consumer_v1.spl:48`), an explanatory comment (zero active workarounds).
- `test/01_unit/compiler/type_infer/fn_value_into_data_slot_receipt_spec.spl` (11/11 PASS) and `test/01_unit/compiler/type_infer/fn_value_into_scalar_and_composite_param_prevention_spec.spl` (5/5 PASS) pass under `rc-74 --mode=interpreter`.
- `$RC74_SIMPLE compile --format=smf` rejects `greet(helper)` (`exit=1`, `E-TYPE-FN-VALUE`) under `SIMPLE_TYPECHECK_PROFILE=critical` and `SIMPLE_TYPECHECK_WARN=1`; positive `greet(helper())` builds and runs natively (`exit=0`, `0:33.35`, `494280 kB`).
- Held at `fix-implemented-verification-pending` because default `compile --format=smf` (Advisory) and `native-build --backend llvm` (both default and `SIMPLE_TYPECHECK_PROFILE=critical`) exit `0` without running `collect_module_typecheck_receipt_v1`.


## 2026-12-18 Closure Verification (`carb2-L2`, `thor` `linux_aarch64`)

- **Verdict:** `closed` (`fixed`) on `03f158655a4`.
- **SEED (`7822808ad2d7`) `--mode=interpreter`:**
  - `test/01_unit/compiler/type_infer/fn_value_into_data_slot_receipt_spec.spl`: `11 total, 11 passed, 0 failed`.
  - `test/01_unit/compiler/type_infer/fn_value_into_scalar_and_composite_param_prevention_spec.spl`: `5 total, 5 passed, 0 failed`.
  - `test/01_unit/compiler/driver/typecheck_fn_value_default_compile_gate_spec.spl`: `4 total, 4 passed, 0 failed`.
- **STAGE2 (`519d0a7279b1`, `pinned-805680411c35`) default Advisory probes:**
  - `compile --format=smf` on `greet(helper)` fails closed with `E-TYPE-FN-VALUE` (`rc=1`).
  - `native-build` (`core-c-bootstrap`) on `greet(helper)` fails closed with `E-TYPE-FN-VALUE` (`rc=1`).
  - `native-build` (`core-c-bootstrap`) on `greet(helper())` builds (`rc=0`) and runs (`rc=0`, stdout `ok`).
