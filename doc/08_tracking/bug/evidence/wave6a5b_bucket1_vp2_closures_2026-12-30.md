# Wave 6A-5b: Stage-2 Verification and Closure of Bucket 1 Verification-Pending Shards (2026-12-30)

## Verified Stage-2 Artifact and Provenance

- **Host environment**: `linux-x86_64` (32 cores, 61 GiB RAM, 48 GiB available, idle load ~2.1)
- **Checkout base (`origin/release/1.0.0`)**: `0d5fe8f9a9c1793c438846f33e23d01a6c9e53cf`
- **Genuine Managed Stage-2 Compiler (`S2`, `stage=stage2`, strict `file -> obj`, officially admitted)**:
  - Path: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/simple`
  - Binary SHA-256: `e7dde9c10790da5638e07460a7118c809b0bdc1778104e88af08ccdcff694bad`
  - Source SHA: `6092edd06d1c694e8d178b9288e4bdf03f578e97`
  - Provenance receipt: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/stage2-provenance.receipt` (`stage2-provenance: pure-simple`, SHA-256 `681c96a9fd115433ca9100f12746363d23c424e90ad3893e64e75de507dde4d7`)
  - Sanity receipt: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/stage2-sanity.receipt` (`stage2-sanity: pass`, SHA-256 `5af7e37ec973edb26f28befa2ccd7d7d9f6061a564a67f74001239465c86eeaa`)
- **Fresh Rust Seed (`SEED`, used for spec replay and Pure-Simple test runner host)**:
  - Path: `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-llvm-seed-bin/simple`
  - Binary SHA-256: `473fad571b72fae129d2d576eca4069a974b1607a2cfcab9a5924446eb3845b4`
- **Execution Envelope**: Zero Cargo builds; zero phased HIR/MIR/OBJ builds; `SIMPLE_FILE_WORKERS=1` on every `native-build`; every probe run sequentially under `systemd-run --user --scope -p MemoryMax=5G` (up to `MemoryMax=10G` only for the whole-compiler RSS probes #3/#4/#9).

## Disposition Summary (2 Closed, 7 Held `verification_pending`)

| # | Bug ID | Severity | Prior Status | Final Status | Verdict Summary |
|---|---|---|---|---|---|
| 1 | `check_costs_two_seconds_per_function_decl_2026-08-10` | P2 | `verification_pending` | **CLOSED** | `S2 check` scales linearly (~1.8 ms/fn parse, ~4.1-4.8 ms/fn HIR+semantic; 1/40/200/400/800 fns in 4.24s/4.42s/5.25s/6.63s/9.77s, all `RC=0`; 4-file 641-fn batch in 6.22s, `537,564 KiB` RSS; negative control `E1001` `RC=1`); `SEED` unit specs 9/9 + 1/1 PASS. |
| 2 | `test_runner_native_producer_failure_reported_as_exit_minus_one_empty_output_2026-11-12` | P2 | `verification_pending` | **CLOSED** | Pure-Simple test runner (`src/app/test_runner_new/main.spl`, `[mode: native]`) invoking `S2` on a 65-module failing spec emitting ~1.48-1.49 MB combined stdout+stderr reported `exit=1` (not `-1`), non-`infrastructure` limit class, and non-empty head+tail stdout and stderr preserving the final `error:` line on BOTH `--native-backend=llvm` and `--native-backend=cranelift`; all 6 supporting specs PASS (`7/7`, `2/2`, `3/3`, `1/1` with `SIMPLE_BIN=S2`, `19/19`, `2/2`, `4/4`). |
| 3 | `flat_pool_reader_mir_lowering_spec_slow_2026-11-12` | P2 | `verification_pending` | **HELD (SKIPPED)** | Blocker `blk_native_flat_pool_remeasure` requires `S2 native-build --entry-closure --threads 2` of the 588-module compiler closure and idle-host wall time judgment (`<= 53.22s`) on `linux_aarch64`, exceeding Wave 6A-5b `MemoryMax=5G` + `SIMPLE_FILE_WORKERS=1` envelope and target architecture. |
| 4 | `interp_frontend_gap_chain_2026-12-14` | P2 | `verification_pending` | **HELD (SKIPPED)** | Blocker `blk_stage2_frontend_interp_gate` requires all 3 gate specs to pass on `S2 run` under 6 GB RSS. Live `S2 run` (`MemoryMax=10G`) of `interpreter_backend_index_store_owned_spec.spl` reached `VmHWM=5,155,304 KiB` (4.92 GiB) at only `32/546` HIR modules after `251s` (>17 min projected, heading over 6 GiB). |
| 5 | `interp_frontend_hir_lowering_rss_over_6gb_2026-12-14` | P2 | `verification_pending` | **HELD (SKIPPED)** | Same live measurement: `S2 run` (`MemoryMax=10G`) of `interpreter_backend_index_store_owned_spec.spl` reached `VmHWM=5,155,304 KiB` at `32/546` HIR modules after `251s`; full 546-module Stage-2 interpreter completion below 6 GiB is still not achieved. |
| 6 | `llvm_backend_specs_hidden_failures_2026-12-22` | P2 | `verification_pending` | **HELD (SKIPPED)** | Blocker `blk_stage2_tag` requires all 8 remaining specs (77 examples) to pass via `S2 run`. Live `S2 run` (`MemoryMax=5G`, `timeout 240s`) on `array_slice_native_lowering_spec.spl` confirmed `tag: [...]` parses cleanly in `S2`, but the 3,806-alias compiler closure took `228.6s` in `surface_freeze` and timed out at `240.29s` (`RC=124`) at `5,269,164 KiB` (~5.03 GiB) before HIR lowering started. |
| 7 | `leak_check_source_hir_spec_timeout_900s_2026_12_12` | P3 | `verification_pending` | **HELD (SKIPPED)** | Blocker `blk_release_cli_leak_check` requires `S2 native-build --entry-closure --threads 2` of the 477-module compiler closure and `./spec < 900s`, exceeding Wave 6A-5b `MemoryMax=5G` + `SIMPLE_FILE_WORKERS=1` envelope. |
| 8 | `native_build_default_worker_budget_26gib_refuses_pool_at_49gb_free_2026-11-09` | P3 | `verification_pending` | **HELD (SKIPPED)** | Blocker `blk_vpl4_pool_at_49g` explicitly requires `MemoryMax=49G -p MemorySwapMax=0` and `>= 2` workers building `src/app/mcp/main.spl`, directly conflicting with Wave 6A-5b strict `MemoryMax=5G`/`10G` and `SIMPLE_FILE_WORKERS=1` constraints. |
| 9 | `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13` | P2 | `verification_pending` | **HELD (SKIPPED)** | Live `S2 run` (`MemoryMax=10G`) of `interpreter_backend_index_store_owned_spec.spl` reached `VmHWM=5,155,304 KiB` at only `32/546` HIR modules after `251s` (projected >17 min and >6 GiB); skipped cleanly per the >10 min / >12G cutoff. |

## Detailed Measurements for Closed Shards

### 1. `check_costs_two_seconds_per_function_decl_2026-08-10` — CLOSED

- **Ancestry check**: `check_command_rejects_every_file_cold_hir_mismatch_2026-12-23` fix (`75268f7c578`) and prior `type_infer` fixes are ancestors of `S2` source SHA `6092edd06d1c694e8d178b9288e4bdf03f578e97` (`git merge-base --is-ancestor` exit 0).
- **Stage-2 Native `S2 check` Scaling Probes (`linux-x86_64`, `MemoryMax=5G`)**:
  - `test/fixtures/app/check/check_transient_valid.spl`: `RC=0`, `parse=204ms`, `hir=243ms`, `wall=4.71s`, `maxrss=287,008 KiB`, stdout: `Semantic check passed with complete syntax and semantic coverage (1 file(s))`.
  - 1-fn probe (`f1.spl`): `RC=0`, `parse=201ms`, `hir=241ms` (delta HIR `40ms`), `wall=4.24s`, `maxrss=287,360 KiB`.
  - 40-fn probe (`f40.spl`): `RC=0`, `parse=276ms`, `hir=411ms` (delta HIR `135ms`), `wall=4.42s`, `maxrss=286,720 KiB`.
  - 200-fn probe (`f200.spl`): `RC=0`, `parse=551ms`, `hir=1270ms` (delta HIR `719ms`), `wall=5.25s`, `maxrss=404,904 KiB`.
  - 400-fn probe (`f400.spl`): `RC=0`, `parse=930ms`, `hir=2571ms` (delta HIR `1641ms`), `wall=6.63s`, `maxrss=711,972 KiB`.
  - 800-fn probe (`f800.spl`): `RC=0`, `parse=1740ms`, `hir=5565ms` (delta HIR `3825ms`), `wall=9.77s`, `maxrss=1,181,064 KiB`.
  - Multi-file batch (`S2 check f1.spl f40.spl f200.spl f400.spl`, 641 functions in one process): `RC=0`, `wall=6.22s`, `maxrss=537,564 KiB`, stdout: `Semantic check passed with complete syntax and semantic coverage (4 file(s))`.
  - Negative control (`broken.spl` calling `missing_var_xyz`): `RC=1`, `error[E1001]: unresolved name: missing_var_xyz`, `1 error(s) found in 1 of 1 file(s)`.
- **Resolution of original defect and blocker**:
  - Original report: `~2.0s/fn` parse + `~20s` fixed startup per worker; 2026-11-06 seed-interpreted check had 4x quadratic semantic growth from 200 to 400 fns.
  - Native compiled Stage-2 `S2 check` reduces fixed startup to `~4.0s` (amortized to ~0s per additional file in multi-file invocations), parse to `~1.8 ms/fn` linear O(N) (>1000x faster), and HIR+semantic to `~4.1-4.8 ms/fn` (`400/200` ratio = `2.28x`, `800/400` ratio = `2.33x`, total marginal wall `~6.0 ms/fn`), with `RC=0` and full semantic coverage.
- **Fresh Seed Unit Spec Replay (`SEED`, `473fad571b72`, `MemoryMax=5G`)**:
  - `test/01_unit/compiler/types/type_infer_generalize_and_symbol_id_dict_spec.spl`: **9/9 PASS** (`RC=0`, `3919ms`).
  - `test/01_unit/compiler/driver/check_mode_short_circuit_spec.spl`: **1/1 PASS** (`RC=0`).

### 2. `test_runner_native_producer_failure_reported_as_exit_minus_one_empty_output_2026-11-12` — CLOSED

- **Ancestry check**: C runtime splice-tail fix (`src/runtime/runtime_process_owned.c`), Pure-Simple `classify_scoped_child_scope` fix (`src/app/test_runner/nogc_sync_mut/native_owned_process.spl`), and `bounded_native_compile_output` head+tail fix (`src/app/test_runner/nogc_sync_mut/test_runner_execute.spl`) all landed Dec 8-9, 2026, well before `6092edd06d`.
- **Live Pure-Simple Test Runner `--mode=native` End-to-End Verification (`src/app/test_runner_new/main.spl`, `SIMPLE_BINARY=S2`, `SIMPLE_FILE_WORKERS=1`, `SIMPLE_NATIVE_BUILD_THREADS=1`, `MemoryMax=5G`)**:
  - Target: 65-module failing spec (`big_broken_spec.spl`) whose raw `S2 native-build` emits `579,363` bytes stderr + `91,460` bytes stdout (`RAW_RC=1`).
  - **LLVM backend (`--native-backend=llvm`)**: `RUNNER_RC=1`, runner invoked `S2` (`producer_sha256=e7dde9c10790da56...`) in `[mode: native]`; producer emitted ~480 KB stdout (`...[truncated 476278 chars]...`) and ~1.01 MB stderr (`...[truncated 1006740 chars]...`, ~1.49 MB combined); runner `Error:` line printed:
    `Error: Native backend compilation failed: llvm (exit=1, limit=memory, budget=pass, completion=unavailable)` with non-empty head+tail stdout and stderr preserving the final `error: file-worker pool worker unit crashed ... exit=1 failed_modules=105 claims=112` line.
  - **Cranelift backend (`--native-backend=cranelift`)**: `RUNNER_RC=1`, runner invoked `S2` (`producer_sha256=e7dde9c10790da56...`) in `[mode: native]`; producer emitted ~478 KB stdout (`...[truncated 473909 chars]...`) and ~1.01 MB stderr (`...[truncated 1003997 chars]...`, ~1.48 MB combined); runner `Error:` line printed:
    `Error: Native backend compilation failed: cranelift (exit=1, limit=memory, budget=pass, completion=unavailable)` with non-empty head+tail stdout and stderr preserving the final `error: file-worker pool worker unit crashed ... exit=1 failed_modules=97 claims=112` line.
  - Neither backend misreported `exit=-1`, neither misclassified as `limit=infrastructure`, and neither returned empty stdout/stderr.
- **Fresh Seed & Stage-2 Producer Supporting Spec Replay (`SEED`, `473fad571b72`, `MemoryMax=5G`)**:
  - `test/02_integration/compiler/backend/native_producer_failure_diagnostics_spec.spl` (with `SIMPLE_BIN=S2`): **1/1 PASS** (`RC=0`, `9171ms`, verifies `S2 compile --format=native --backend=cranelift` returns `exit=1` and preserves `this_function_does_not_exist_vpl2`).
  - `test/01_unit/lib/nogc_sync_mut/test_runner/native_owned_process_classification_spec.spl`: **7/7 PASS** (`RC=0`, `344ms`).
  - `test/01_unit/lib/nogc_sync_mut/io/resource_scope_failed_child_diagnostics_spec.spl`: **2/2 PASS** (`RC=0`, `395ms`, verifies bounded capture head+tail retention on flood child output; previously 1/2 FAIL before the C runtime fix).
  - `test/01_unit/lib/test_runner/wa_src_lane7_scoped_child_projection_spec.spl`: **3/3 PASS** (`RC=0`, `284ms`).
  - `test/01_unit/app/test/coverage_wrapper_fail_closed_spec.spl`: **19/19 PASS** (`RC=0`).
  - `test/01_unit/app/buildrunner/portable_process_hal_spec.spl`: **2/2 PASS** (`RC=0`).
  - `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`: **4/4 PASS** (`RC=0`).

## Detailed Hold Notes for the 7 Skipped Shards

- **`interp_frontend_gap_chain_2026-12-14`, `interp_frontend_hir_lowering_rss_over_6gb_2026-12-14`, `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13`**: Live `S2 run` (`MemoryMax=10G`, `SIMPLE_LIB=src`) on `interpreter_backend_index_store_owned_spec.spl` reached `VmHWM=5,155,304 KiB` (4.92 GiB) at only `done=32/546` HIR modules after `251s` (projected >17 min and >6 GiB). `interpreter_mut_param_copyout_spec.spl` finished in `71.56s` at `3,436,924 KiB` (subprocess-isolated spec, requiring `SIMPLE_BIN`), leaving the 546-module in-process interpreter HIR lowering bottleneck unresolved. All three stay `verification_pending`.
- **`llvm_backend_specs_hidden_failures_2026-12-22`**: Live `S2 run` (`MemoryMax=5G`, `timeout 240s`, `SIMPLE_LIB=src`) on `test/01_unit/compiler/mir/array_slice_native_lowering_spec.spl` confirmed `selfhosted_parser_refuses_tag_after_spec_name_2026-12-24` (`6049ffc9ec`) is present in `S2` (no parse error), but `surface_alias` expanded 3,806 aliases, `surface_freeze` finished at `228.6s`, and the run hit `timeout 240s` (`RC=124`) at `5,269,164 KiB` before HIR lowering started. All 8 specs import the full frontend+HIR+MIR+LLVM closure and stay `verification_pending`.
- **`flat_pool_reader_mir_lowering_spec_slow_2026-11-12` & `leak_check_source_hir_spec_timeout_900s_2026_12_12`**: Blockers require `S2 native-build --entry-closure --threads 2` of 588-module and 477-module whole-compiler spec closures (and `linux_aarch64` idle-host wall comparison for `flat_pool`), exceeding Wave 6A-5b `MemoryMax=5G` + `SIMPLE_FILE_WORKERS=1` limits. Stay `verification_pending`.
- **`native_build_default_worker_budget_26gib_refuses_pool_at_49gb_free_2026-11-09`**: Blocker `blk_vpl4_pool_at_49g` explicitly demands `MemoryMax=49G -p MemorySwapMax=0` and `>= 2` workers building `src/app/mcp/main.spl`, directly conflicting with Wave 6A-5b's strict `MemoryMax=5G`/`10G` and `SIMPLE_FILE_WORKERS=1` rules. Stays `verification_pending`.
