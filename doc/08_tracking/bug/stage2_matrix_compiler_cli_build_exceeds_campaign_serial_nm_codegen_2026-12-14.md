# Stage 2 matrix compiler_cli_build row exceeds the campaign budget: strict nm admission forces serial codegen lane

Status: fix-implemented-verification-pending. Severity: P2 (Stage 2 matrix cannot finish within the default campaign budget; workaround exists).
Reported 2026-12-14, Windows llvm-mingw UCRT Phase 2.

## Observed
Windows llvm-mingw UCRT Phase 2 (pinned source e0b0585c54aa, Stage 2 compiler sha256 0b160f8f877af3ed7b2a70da4910c7937267a09d4e77b362093636fee73171af): the Stage 2 compiler-test matrix (bootstrap-phase-verification.shs, phase=stage2, strategy=normal) hit the global campaign deadline (campaign_timeout_seconds=14400 = default 7200 x worker-fit scale 2) with campaign_module_started=0. The entire 4 h went to the compiler_cli_build row's native-build (4430 modules, file-worker MIR children, best MIR progress 3968/4430, never reached obj/link). Verdict status=124, VERDICT ABORTED stage=stage2-compiler-tests. Workers: requested 3, host budget fit 2 (worker floor 18874368 KiB x 150%, cap 60817408 KiB) on an 80-thread host with ~95 GB available. Codegen ran with 'concurrency=1 (serial lane in this process: strict native tool admission (nm symbol check runs in the serial lane))', emitted at src/compiler/80.driver/driver_aot_codegen_pool_v1.spl:110, which serializes codegen for the whole row. Workaround in use: explicit BOOTSTRAP_VERIFY_CAMPAIGN_TIMEOUT_SECONDS=43200 on admit-built-stage2-compiler-tests.shs (explicit values are not scaled). Expected: the matrix completes within the default scaled campaign budget; nm admission should not force the whole codegen pool serial.

## Reproduce
Run bootstrap-phase-verification.shs with phase=stage2, strategy=normal on the Windows UCRT lane; the compiler_cli_build row's native-build consumes the whole campaign budget.

## 2026-12-18 Lane W1 Windows Verification (`3f7adfedb100`)

- Confirmed source contracts in `src/compiler/70.backend/backend/llvm_backend_tools.spl:326` (`llvm_object_tool_choice_v1`) and `src/compiler/80.driver/driver_aot_codegen_pool_v1.spl:120` (`_driver_codegen_pool_lane_reason_for_tool_v1`) are intact (`codegen_pool_strict_gnu_clang_spec.spl` timed out at 115s under `cargo-w1/debug/simple.exe run` due to compiler driver import closure in debug seed).
- Held at `fix-implemented-verification-pending` under `blk_w4_stage2_matrix_concurrency_gt1` (Windows llvm-mingw UCRT Stage 2 `compiler_cli_build` matrix run showing `concurrency>1` remains pending).
