# CRT startup: undefined extern providers and unqualified start path (PR #15995 follow-up, 2026-12-11)

Status: **verification-pending** (all five items source-resolved on release/1.0.0; re-verified 2026-12-11 by source audit. Nothing executed: no real link/loader run yet).
Source: BLOCKING review comments on merged PR #15995 (ad8e786be5d). Source-presence specs do not
prove link/execute; each item needs real link/loader evidence.

## 1. Externs with no definition anywhere under `src/`
Status: **verification-pending** (source-resolved by 0f2e29fa6a2b / 83a7641185e9 / 33e5c466b26c: `crt_common.spl:209,219` defines `spl_crt_zero_range_v1` / `spl_crt_run_array_v1` as `@export(C)` pure Simple over `spl_store_u8` / `spl_load_i64`; `crt_windows.spl:209,331` defines `spl_win_cstr_to_text_v1` / `spl_win_argv_to_ptr_v1`; pinned by `test/01_unit/runtime/pure_simple_platform_crts_and_entry_spec.spl:58-78`). Line numbers below are the original filing.
- `src/runtime/startup/common/crt_common.spl:20` `spl_crt_zero_range_v1` (used :143) - can be a byte loop over `spl_store_u8`.
- `src/runtime/startup/common/crt_common.spl:22` `spl_crt_run_array_v1` (used :151, :155) - needs item 2.
- `src/runtime/startup/windows/crt_windows.spl:17` `spl_win_cstr_to_text_v1` (used :89) - reuse algorithms in
  `core_process_observation.spl:804-835` / `core_fs.spl:348-363` with GetProcessHeap/HeapAlloc.
- `src/runtime/startup/windows/crt_windows.spl:19` `spl_win_argv_to_ptr_v1` (used :91).
Reusable intrinsics: `spl_load_u8/spl_store_u8/spl_load_i64/spl_store_i64`
(`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:2332`).

## 2. Missing raw indirect void-call intrinsic
Status: **verification-pending** (source-resolved: `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:2340-2344` emits an `alwaysinline` LLVM definition of `spl_call_void0_v1` (inttoptr + `call void`, target calling convention from the LLVM target); pinned by `test/01_unit/compiler/backend/llvm_direct_extern_abi_spec.spl:227` and `test/04_smoke/native_llvm_crt_common_intrinsics.spl`). Non-LLVM backends get no definition, so they fail at link (unresolved symbol) rather than silently. Not executed.
Normal `fn()` lowering calls `rt_closure_func_ptr`; `spl_crt_run_array_v1` needs a compiler-owned
`spl_call_void0_v1(fn_ptr: i64)` (target-correct stack/shadow-space; fail closed on other backends).

## 3. start.spl arg-count mismatch
Status: **verification-pending** (source-resolved on release/1.0.0 by 83a7641185e9 / 33e5c466b26c: `crt_common.spl` now exports a 3-arg `__spl_start(argc, argv, envp)` that forwards to the 7-arg `__spl_start_with_arrays`; pinned by `test/01_unit/runtime/pure_simple_platform_crts_and_entry_spec.spl:65`). Not executed: no real link/loader run yet.
`src/runtime/startup/linux/{x86_64/start.spl:24, x86/start.spl:29, arm64/start.spl:30, riscv64/start.spl:35}`
call `__spl_start` with 3 args (argc, argv, envp) but `crt_common.spl:146` defines it with 7
(`argc, argv, envp, init_start, init_end, fini_start, fini_end`).

## 4. Windows allocation before init
Status: **verification-pending** (source-resolved by 33e5c466b26c: `__spl_start_win` calls `spl_thread_init()` before `spl_win_wide_argv_v1()` and `__spl_start_after_thread_init`; pinned by the same spec, lines 110-132). Not executed: no Windows link/loader run yet.
`src/runtime/startup/windows/crt_windows.spl:88-91` parses `[text]` (allocates) before
`spl_thread_init` / `spl_init_args`, contradicting the order invariant at `crt_common.spl:7-8`.

## 5. argv pointer type
Status: **verification-pending** (source-resolved by 33e5c466b26c: `spl_win_argv_to_ptr_v1` (`crt_windows.spl:331`) HeapAllocs a NUL-terminated `char**` and copies each argument into its own C string; `rt_array_data_ptr` no longer appears under `src/runtime/startup/`; pinned by the spec lines 46 and 79). Not executed.
`rt_array_data_ptr(args)` must NOT be returned as `char**` (`crt_windows.spl:91` provider): it yields
tagged text handles, not C strings.

## Acceptance
Real link + loader qualification on the Windows MSVC row (not source-presence checks), with the
four providers defined under `src/`, TDD spec first.

## Linux qualification attempt (2026-12-16) — not run
Status: **FAIL, nothing executed.** No item status above changes. The Acceptance bar is still the Windows MSVC link +
loader run.

The planned Linux run (WSL `simple-crt-check-20261212`, x86_64) needed a new self-hosted compiler built from
`4e486d0340f7c3ff98b5a56197d3e2897cff4884`. That build (producer `rc-1.0.0-rc.76`) failed at the Stage 4 link:
`Stage4 process provider definitions differ from the exact ABI` (102 symbols; `bin_status: failed`, `bin_sha256: none`).
So the 8 CRT specs and the native CRT smoke (`test/04_smoke/native_llvm_crt_common_intrinsics.spl`) were **not run**.
Cause and recovery options: `doc/08_tracking/bug/stage4_provider_abi_producer_source_skew_2026-12-16.md`.
Evidence: `doc/08_tracking/evidence/linux_wsl_postbuild_qualification_2026-12-16.md`.

## Linux qualification (2026-12-18)
Status: **partial — 8/8 CRT specs PASS (`simple run --mode=interpreter`); Native CRT smoke FAIL at HIR lowering (`build_rc=1`).** No item status above changes (`verification-pending`); Windows MSVC link + loader acceptance remains pending.

Host: WSL `simple-crt-check-20261212` (Linux x86_64).
Binary: `/var/tmp/simple-s2prod-out/bin/simple`, sha256 `de5147a45b3493f522a267da3f5be52c6acc89dba10161b71e1870552648065f`, `--version` `Simple v1.0.0-rc.1` (`receipt.sdn` `phase: 4`, `variant: release`, `composition: core-host-slim`).
Source: `/var/tmp/simple-seedboot-src` at `349501741d20533f80038333f5816aee19ea892a`.
Invocation: `core-host-slim` omits `simple_test_runner` (`simple test` exits `rc=2`), so all 8 CRT specs ran directly via `simple run --mode=interpreter` with `SIMPLE_LIB=/var/tmp/simple-seedboot-src/src`.
Log root: `C:/dev/simple-linux-crt-wsl-20261212/postbuild/`.
Evidence: `doc/08_tracking/evidence/linux_wsl_postbuild_qualification_2026-12-18.md`.

| `summary.txt` name | spec | rc | result | peak_kb |
|---|---|---|---|---|
| `crt_pure_simple_platform_crts_and_entry_spec` | `test/01_unit/runtime/pure_simple_platform_crts_and_entry_spec.spl` | `0` | `Results: 7 total, 7 passed, 0 failed` | `1300864` |
| `crt_pure_simple_crt_architecture_abi_spec` | `test/01_unit/runtime/pure_simple_crt_architecture_abi_spec.spl` | `0` | `Results: 5 total, 5 passed, 0 failed` | `1265936` |
| `crt_runtime_owner_spec` | `test/01_unit/compiler/backend/runtime_owner_spec.spl` | `0` | `Results: 12 total, 12 passed, 0 failed` | `1740272` |
| `crt_pure_simple_runtime_owner_and_abi_spec` | `test/03_system/runtime/pure_simple_runtime_owner_and_abi_spec.spl` | `0` | `Results: 3 total, 3 passed, 0 failed` | `1273004` |
| `crt_pure_simple_startup_and_crt_spec` | `test/03_system/runtime/pure_simple_startup_and_crt_spec.spl` | `0` | `Results: 3 total, 3 passed, 0 failed` | `1138388` |
| `crt_genuine_shs_bootstrap_and_supervisor_spec` | `test/03_system/app/bootstrap/genuine_shs_bootstrap_and_supervisor_spec.spl` | `0` | `Results: 3 total, 3 passed, 0 failed` | `1275900` |
| `crt_pure_simple_dual_effect_and_perf_gate_spec` | `test/03_system/runtime/pure_simple_dual_effect_and_perf_gate_spec.spl` | `0` | `Results: 2 total, 2 passed, 0 failed` | `1136864` |
| `crt_pure_simple_abi_cutover_and_qualification_spec` | `test/03_system/app/runtime/feature/pure_simple_abi_cutover_and_qualification_spec.spl` | `0` | `Results: 3 total, 3 passed, 0 failed` | `1288056` |

### Native CRT smoke (2026-12-18)
Command: `SIMPLE_NATIVE_BUILD_RUST=0 SIMPLE_EXECUTION_MODE=interpret /var/tmp/simple-s2prod-out/bin/simple native-build --backend llvm --runtime-owner c --runtime-bundle core-c-bootstrap --mode one-binary --threads 1 test/04_smoke/native_llvm_crt_common_intrinsics.spl -o /var/tmp/simple-s2prod-out/tmp/crt_smoke`
- build: `build_rc=1`, `peak_kb=825608` (`crt_smoke_build.log`: HIR lowering error `unresolved name: crt_second_address` at `:76:38` and `unresolved name: crt_third_address` at `:77:38`).
- run: `smoke_rc=SKIPPED`, `smoke_out=none` (`build_failed_rc_1`).
- Verdict: **FAIL at HIR lowering (`build_rc=1`; items 1–5 remain verification-pending).**
