# Wave 6A-4a: Genuine Managed Stage-2 Verification and Closure of 9 Pure-Simple P2 Shards (2026-12-30)

## Verified Stage-2 Artifact and Provenance

- **Host environment**: `linux-x86_64`
- **Checkout base (`origin/release/1.0.0`)**: `9acad51d7a`
- **Genuine Managed Stage-2 Compiler (`S2`, `stage=stage2`, strict `file -> obj`, officially admitted)**:
  - Path: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/simple`
  - Binary SHA-256: `e7dde9c10790da5638e07460a7118c809b0bdc1778104e88af08ccdcff694bad`
  - Source SHA: `6092edd06d1c694e8d178b9288e4bdf03f578e97`
  - Provenance receipt: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/stage2-provenance.receipt` (`stage2-provenance: pure-simple`, SHA-256 `681c96a9fd115433ca9100f12746363d23c424e90ad3893e64e75de507dde4d7`)
  - Sanity receipt: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/stage2-sanity.receipt` (`stage2-sanity: pass`, SHA-256 `5af7e37ec973edb26f28befa2ccd7d7d9f6061a564a67f74001239465c86eeaa`)
  - Managed bootstrap log: `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/.system_generated/tasks/task-6987.log` (`PASS - 7 of 7 form(s) compared, no name of a finished call is visible`, `stage2-sanity.env` `status=pass`, `checks_run=5`)
- **Fresh Rust Seed (`SEED`, used for spec replay and canonical `close bug --dry-run`)**:
  - Path: `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-llvm-seed-bin/simple`
  - Binary SHA-256: `473fad571b72fae129d2d576eca4069a974b1607a2cfcab9a5924446eb3845b4`
- **Execution Envelope**: Zero phased HIR/MIR/OBJ builds; `SIMPLE_FILE_WORKERS=1` on every `S2 native-build`; every `S2` and `SEED` invocation wrapped sequentially in `systemd-run --user --scope -p MemoryMax=5G -p TasksMax=512`; compiled native binaries run under `MALLOC_PERTURB_=170` or `MALLOC_PERTURB_=165` (and `SIMPLE_NATIVE_TEXT_RC=3` where required).

## Summary Table (9 / 9 PASS and Closed)

| # | Bug ID | Severity | Prior Status | Final Status | Stage-2 Verification Summary |
|---|---|---|---|---|---|
| 1 | `native_untyped_module_lambda_for_generic_parameter_refused_2026-12-25` | P2 | `verification_pending` | **CLOSED** | `S2` LLVM native scalars+init (`x! x! hi! 5 3.0`), poly+struct/class (`ok 7 2.5 7 7 9`), and 4/4 fail-closed refusals (`solo`, `conflict`, `optret`, `unbound_ret`) PASS; seed specs 3/3 + 15/15 PASS. |
| 2 | `untyped_var_collection_binding_loses_identity_2026-10-10` | P2 | `verification_pending` | **CLOSED** | `S2` native `diff_untyped_var_collection/main.spl` PASS on BOTH LLVM and Cranelift (`len=2 first=1 has=true`); empty `val`/`var`, untyped param array/dict, plain slots PASS, non-coll/non-int traps exit 1; seed specs 1/1 + 2/2 + 5/5 PASS. |
| 3 | `puresql_native_mir_failures_2026_10_25` | P2 | `verification_pending` | **CLOSED** | `S2` native `puresql_shapes.spl` PASS on BOTH LLVM and Cranelift with 0 `W-JOIN-UNTYPED-WORD` warnings, `RUN_RC=0` under `MALLOC_PERTURB_=170`, stdout `true false 9 9 xyz`; `self.bitmap!` desc90 probe prints `c4`; seed specs 8/8 + 4/4 PASS. |
| 4 | `selfhosted_comprehension_refused_shapes_2026-12-24` | P2 | `verification_pending` | **CLOSED** | `S2` LLVM native (default and `SIMPLE_NATIVE_TEXT_RC=3`) and `S2 run` PASS on BOTH `comprehension_refused_shapes.spl` and `comprehension_over_text.spl`; seed specs 7/7 + 2/2 PASS. |
| 5 | `stage2_mir_shard_flat_pool_text_len_minus1_2026_10_22` | P2 | `verification_pending` | **CLOSED** | `S2` LLVM native (default and `SIMPLE_NATIVE_TEXT_RC=3`, `MALLOC_PERTURB_=165`) PASS on `flat_pool_sanitize_invalid_text.spl` (`RC=0`, `sanitize-invalid-text-ok true true true true`), `native_flat_pool_check_absent_element.spl` (`len1=-1`), and `native_flat_pool_check_freed_element.spl` (`freed 1 ok=false len=-1`, `reused 1 ok=false len=-1`); seed specs 1/1 + 2/2 PASS. |
| 6 | `imported_untyped_param_result_depends_on_names_and_batches_2026-12-24` | P2 | `verification_pending` | **CLOSED** | `S2` LLVM native 4 multi-module builds (`u_first` and `t_first` x `SIMPLE_FILE_WORKER_BATCH=1` and `16`, `MALLOC_PERTURB_=165`) all `RUN_RC=0` with identical stdout (`true / 99 / m:165:true / c:7 / 10 42 u:ok 42 t:hi 166 170 165 170`); seed specs 4/4 + 18/18 + 6/6 PASS. |
| 7 | `native_map_on_unwrapped_record_list_segv_2026-12-30` | P2 | `verification_pending` | **CLOSED** | `S2` LLVM native (default and `SIMPLE_NATIVE_TEXT_RC=3`, `MALLOC_PERTURB_=165`) PASS on `map_on_unwrapped_record_list.spl` (`1 2`) and extended `Result.expect`/`unwrap_or` + `Option.unwrap`/`expect`/`unwrap_or`/`??` + `Dict.get.unwrap_or([])` + `enumerate`/`filter`/`any`/`all`/`count`/`fold` probe (`RC=0`); seed specs 8/8 + 9/9 PASS. |
| 8 | `array_find_over_record_elements_refused_native_2026-12-30` | P2 | `verification_pending` | **CLOSED** | `S2` LLVM native `test/fixtures/native/array_find_record_elements/main.spl` (`MALLOC_PERTURB_=165`) `BUILD_RC=0`, `RUN_RC=0`, matches `expected.txt` bit-for-bit (`diff -u` RC=0); `[i64?].find(...)` and non-lambda predicate remain fail-closed (`BUILD_RC=1`); seed specs 4/4 + 11/11 PASS. |
| 9 | `bootstrap_scope_reuse_check_not_run_2026-12-23` | P2 | `verification_pending` | **CLOSED** | Managed `bootstrap-from-scratch.sh` at `6092edd06d` (contains `2d84b96eb27`) emitted `PASS - 7 of 7 form(s) compared, no name of a finished call is visible` before Stage-2 admission; direct `check-stage2-interp-scope-reuse.shs --stage2 S2` PASS (`RC=0`); wiring selftest 5/5, reuse selftest 9/9, stale selftest 3/3 PASS; `stage2_scope_reuse_run_spec.spl` 1/1 and `stage2_scope_reuse_forms_prevention_spec.spl` 1/1 PASS with `SIMPLE_NATIVE_COMPILER=S2`. |

## Detailed Stage-2 Probe and Spec Measurements

### 1. `native_untyped_module_lambda_for_generic_parameter_refused_2026-12-25` — CLOSED

- **Stage-2 Native Probes (`S2`, `stage=stage2`, `--backend llvm`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=170`)**:
  - `s1_scalars.spl` (`ag(UP, "x")`, module-level `val R: text = ag(UP, "x")`, local `s`, `ag(INC, 4)`, `ag(DBL, 1.5)`): `BUILD_RC=0`, `RUN_RC=0`, stdout `x!\nx!\nhi!\n5\n3.0`.
  - `s1_poly.spl` (polymorphic `SAME` across `text`/`i64`/`f64`/`Box` struct + `GET_N` on `Box` and `Holder` class): `BUILD_RC=0`, `RUN_RC=0`, stdout `ok 7 2.5 7 7 9`.
  - 4 negative fail-closed controls (`solo(UP)`, `both(SAME, "x", 4)`, `maybe(F, 1.5)` returning `T?`, `mk(F, 4)` returning `U`): all `BUILD_RC=1` with `the function type of the module lambda ... is not known where it is used`.
- **Fresh Seed Spec Replay (`SEED`, `473fad571b72`)**:
  - `test/01_unit/compiler/mir/untyped_module_lambda_generic_param_native_spec.spl`: `3/3 PASS` (`RC=0`).
  - `test/01_unit/compiler/mir/untyped_lambda_place_type_native_spec.spl`: `15/15 PASS` (`RC=0`).

### 2. `untyped_var_collection_binding_loses_identity_2026-10-10` — CLOSED

- **Stage-2 Native Probes (`S2`, `stage=stage2`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=170`)**:
  - `test/fixtures/bootstrap/stage2_micro/diff_untyped_var_collection/main.spl` (`--backend llvm`): `BUILD_RC=0`, `RUN_RC=0`, stdout `len=2 first=1 has=true`.
  - `test/fixtures/bootstrap/stage2_micro/diff_untyped_var_collection/main.spl` (`--backend cranelift`): `BUILD_RC=0`, `RUN_RC=0`, stdout `len=2 first=1 has=true`.
  - `s2_empty_and_param.spl` (`--backend llvm`, unpushed empty `val`/`var` `.get`/`.at`/`.first`/`.last`, untyped param array/dict access including `0`/`false`/`""`/`f64`/missing/neg/OOB, and plain typed slots): `BUILD_RC=0`, `RUN_RC=0`, stdout matches `vg=true va=true vf=true vl=true / mg=true ma=true mf=true ml=true / i=20 at=30 neg=true oob=true emp=true / s=hi es=[] / f=1.5 hf=1.5 tf=2.25 eh=true et=true / da=42 dal=42 dz=0 dno=false des=[] df=3.5 dmiss=true / a=10 s=hi f=2.5 d=77 / loc=99`.
  - Traps (`grab(42, 0)` non-collection and `grab([10, 20, 30], "a")` non-int array index): both `BUILD_RC=0`, `RUN_RC=1` (clean runtime trap).
- **Fresh Seed Spec Replay (`SEED`, `473fad571b72`)**:
  - `test/01_unit/compiler/mir/untyped_var_empty_array_push_get_native_repro_spec.spl`: `1/1 PASS` (`RC=0`).
  - `test/01_unit/compiler/mir/untyped_var_empty_array_push_get_native_prevention_spec.spl`: `2/2 PASS` (`RC=0`).
  - `test/01_unit/compiler/mir/untyped_empty_array_and_param_get_native_spec.spl`: `5/5 PASS` (`RC=0`).

### 3. `puresql_native_mir_failures_2026_10_25` — CLOSED

- **Stage-2 Native Probes (`S2`, `stage=stage2`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=170`)**:
  - `test/fixtures/repro/rel100_c21f_b/puresql_shapes.spl` (`--backend llvm`): `BUILD_RC=0`, `W-JOIN-UNTYPED-WORD=0`, `RUN_RC=0`, stdout `true false 9 9 xyz`.
  - `test/fixtures/repro/rel100_c21f_b/puresql_shapes.spl` (`--backend cranelift`): `BUILD_RC=0`, `W-JOIN-UNTYPED-WORD=0`, `RUN_RC=0`, stdout `true false 9 9 xyz`.
  - `s3_desc90.spl` (open shape from description lines 90-91: `val strategy = self.bitmap! ; name_of(strategy)`): `BUILD_RC=0`, `RUN_RC=0`, stdout `c4`.
- **Fresh Seed Spec Replay (`SEED`, `473fad571b72`)**:
  - `test/01_unit/compiler/50.mir/puresql_native_mir_causes_spec.spl`: `8/8 PASS` (`RC=0`).
  - `test/01_unit/compiler/mir/native_trait_option_rewrap_prevention_spec.spl`: `4/4 PASS` (`RC=0`).

### 4. `selfhosted_comprehension_refused_shapes_2026-12-24` — CLOSED

- **Stage-2 Native and Interpreter Probes (`S2`, `stage=stage2`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=170`)**:
  - `test/fixtures/repro/bugclose_r1/comprehension_refused_shapes.spl`:
    - `--backend llvm`: `BUILD_RC=0`; default `RUN_RC=0` and `SIMPLE_NATIVE_TEXT_RC=3` `RUN_RC=0`, both printing `tuple 3 7 / dict comprehension 3 9 / over a dict 2`.
    - `S2 run` (interpreter): `RC=0`, identical stdout.
  - `test/fixtures/repro/bugclose_r1/comprehension_over_text.spl`:
    - `--backend llvm`: `BUILD_RC=0`; default `RUN_RC=0` and `SIMPLE_NATIVE_TEXT_RC=3` `RUN_RC=0`, both printing `<a><é><한> / <x><y> / <a!><c!> / <F><I><E><L><D> / <a><+><b> / 1 1 / 0 / 5`.
    - `S2 run` (interpreter): `RC=0`, identical stdout.
- **Fresh Seed Spec Replay (`SEED`, `473fad571b72`)**:
  - `test/01_unit/compiler/mir/comprehension_shapes_native_spec.spl`: `7/7 PASS` (`RC=0`).
  - `test/01_unit/compiler/mir/comprehension_over_text_native_spec.spl`: `2/2 PASS` (`RC=0`).

### 5. `stage2_mir_shard_flat_pool_text_len_minus1_2026_10_22` — CLOSED

- **Stage-2 Native Probes (`S2`, `stage=stage2`, `--backend llvm`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=165`)**:
  - `test/fixtures/compiler/flat_pool_sanitize_invalid_text.spl`: `BUILD_RC=0`; default `RUN_RC=0` and `SIMPLE_NATIVE_TEXT_RC=3` `RUN_RC=0`, both printing `sanitize-invalid-text-ok true true true true` after refusing all 4 invalid handles with `input_length=-1`.
  - `test/fixtures/repro/rel100_c21f/native_flat_pool_check_absent_element.spl`: `BUILD_RC=0`; default `RUN_RC=0` and `SIMPLE_NATIVE_TEXT_RC=3` `RUN_RC=0`, both printing `scalar len=-1`, `literal n=3 len1=-1`, `pushed n=3 len1=-1` (and `loop len=-1` on index 1).
  - `test/fixtures/repro/rel100_c21f/native_flat_pool_check_freed_element.spl`: `BUILD_RC=0`; default `RUN_RC=0` and `SIMPLE_NATIVE_TEXT_RC=3` `RUN_RC=0`, both printing `freed 1 ok=false len=-1` and `reused 1 ok=false len=-1`.
- **Fresh Seed Spec Replay (`SEED`, `473fad571b72`)**:
  - `test/01_unit/compiler/frontend/flat_pool_invalid_text_guard_spec.spl`: `1/1 PASS` (`RC=0`).
  - `test/01_unit/compiler/50.mir/flat_pool_text_slot_guard_native_spec.spl`: `2/2 PASS` (`RC=0`).

### 6. `imported_untyped_param_result_depends_on_names_and_batches_2026-12-24` — CLOSED

- **Stage-2 Multi-Module Native Probes (`S2`, `stage=stage2`, `--backend llvm`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=165`)**:
  - 6-module project (`batch_u`, `batch_t`, `caller_u`, `caller_t`, `m_lib` with `Meter.eval_any`/`show_any` + top-level `eval_any`, colliding typed `c_lib.eval_any`/`show_any`) built across 4 combinations:
    1. `main_u_first.spl`, `SIMPLE_FILE_WORKER_BATCH=1`: `BUILD_RC=0`, `RUN_RC=0`
    2. `main_t_first.spl`, `SIMPLE_FILE_WORKER_BATCH=1`: `BUILD_RC=0`, `RUN_RC=0`
    3. `main_u_first.spl`, `SIMPLE_FILE_WORKER_BATCH=16`: `BUILD_RC=0`, `RUN_RC=0`
    4. `main_t_first.spl`, `SIMPLE_FILE_WORKER_BATCH=16`: `BUILD_RC=0`, `RUN_RC=0`
  - All 4 binaries produced identical stdout: `true / 99 / m:165:true / c:7 / 10 42 u:ok 42 t:hi 166 170 165 170`.
- **Fresh Seed Spec Replay (`SEED`, `473fad571b72`)**:
  - `test/01_unit/compiler/50.mir/imported_untyped_param_surface_fact_spec.spl`: `4/4 PASS` (`RC=0`).
  - `test/01_unit/compiler/50.mir/untyped_param_callers_agree_spec.spl`: `18/18 PASS` (`RC=0`).
  - `test/01_unit/compiler/hir/imported_untyped_param_callable_row_prevention_spec.spl`: `6/6 PASS` (`RC=0`).

### 7. `native_map_on_unwrapped_record_list_segv_2026-12-30` — CLOSED

- **Stage-2 Native Probes (`S2`, `stage=stage2`, `--backend llvm`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=165`)**:
  - `test/fixtures/repro/compiler/map_on_unwrapped_record_list.spl`: `BUILD_RC=0`; default `RUN_RC=0` and `SIMPLE_NATIVE_TEXT_RC=3` `RUN_RC=0`, both printing `1 2`.
  - `s7_extended.spl` (`Result<[Row],text>.expect`, `Result<[SRow],text>.expect`, `Result.unwrap_or([])`, `Option.unwrap`/`expect`/`unwrap_or([])`/`?? []`, `Dict<text,[Row]>.get(k).unwrap_or([])`, `enumerate`, `filter.map`, `any`/`all`/`count`/`fold`): `BUILD_RC=0`; default `RUN_RC=0` and `SIMPLE_NATIVE_TEXT_RC=3` `RUN_RC=0`, both printing `r1=1 2|r2=3 4|r3=1 2|r4=5 6|r5=5 6|r6=5 6|r7=5 6|r8=[]|r9=7 8|r10=[]|enum=4|fm=2|hof=true,true,2,3`.
- **Fresh Seed Spec Replay (`SEED`, `473fad571b72`)**:
  - `test/01_unit/compiler/mir/unwrapped_record_list_hof_lowering_spec.spl`: `8/8 PASS` (`RC=0`).
  - `test/01_unit/compiler/mir/enum_payload_array_hof_lowering_spec.spl`: `9/9 PASS` (`RC=0`).

### 8. `array_find_over_record_elements_refused_native_2026-12-30` — CLOSED

- **Stage-2 Native Probes (`S2`, `stage=stage2`, `--backend llvm`, `SIMPLE_FILE_WORKERS=1`, `MALLOC_PERTURB_=165`)**:
  - `test/fixtures/native/array_find_record_elements/main.spl`: `BUILD_RC=0`, `RUN_RC=0`, `diff -u test/fixtures/native/array_find_record_elements/expected.txt` exited `0` (bit-for-bit match across struct, class, enum, and primitive `find`).
  - Negative control `[i64?].find(\e: true)`: `BUILD_RC=1`, refused with `unsupported in stage2: array.find() over a non-primitive element type (only integer, float, bool, char, text, struct, class and enum elements are lowered); write the loop`.
  - Negative control non-lambda predicate `ps.find(is_big)`: `BUILD_RC=1`, refused with `unsupported in stage2: array.find(predicate) with a predicate that is not a one-parameter lambda literal; pass \x: ... or write the loop`.
- **Fresh Seed Spec Replay (`SEED`, `473fad571b72`)**:
  - `test/01_unit/compiler/50.mir/array_find_record_elements_spec.spl`: `4/4 PASS` (`RC=0`).
  - `test/01_unit/compiler/50.mir/lambda_optional_field_spec.spl`: `11/11 PASS` (`RC=0`).

### 9. `bootstrap_scope_reuse_check_not_run_2026-12-23` — CLOSED

- **Managed Stage-2 Bootstrap Verification (`6092edd06d`, contains `2d84b96eb27`)**:
  - Live `scripts/bootstrap/bootstrap-from-scratch.sh` run (`task-6987.log`) built Stage 2 (`e7dde9c10790da5638e07460a7118c809b0bdc1778104e88af08ccdcff694bad`) and emitted `PASS - 7 of 7 form(s) compared, no name of a finished call is visible` from `scripts/check/check-stage2-interp-scope-reuse.shs` before Stage-2 admission (`stage2-sanity.receipt` `stage2-sanity: pass`, `stage2-sanity.env` `status=pass`).
- **Direct Gate and Selftest Replay (`linux-x86_64`)**:
  - `sh scripts/check/check-stage2-interp-scope-reuse.shs --stage2 "$S2"`: `PASS - 7 of 7 form(s) compared, no name of a finished call is visible` (`RC=0`).
  - `sh scripts/check/check-bootstrap-stage2-scope-reuse-wiring-selftest.shs`: `PASS — 5 case(s) checked` (`RC=0`).
  - `sh scripts/check/check-stage2-interp-scope-reuse.shs --selftest`: `PASS - 9 selftest case(s) checked` (`RC=0`).
  - `sh scripts/check/check-bootstrap-stale-runtime-archive-selftest.shs`: `PASS — 3 fixture(s) checked` (`RC=0`).
- **Stage-2 Scope-Reuse Specs (`SIMPLE_NATIVE_COMPILER=S2`)**:
  - `test/01_unit/compiler/interpreter/stage2_scope_reuse_run_spec.spl`: `1/1 PASS` (`RC=0`).
  - `test/01_unit/compiler/interpreter/stage2_scope_reuse_forms_prevention_spec.spl`: `1/1 PASS` (`RC=0`).
