# P4b hand-linked binary SIGSEGVs running most cs/orchestrator/scv specs (invalid array handle)

Status: OPEN (P1)

Diagnostic only (R8, 2026-12-16), not release evidence. Binary: handlink-rel12-p4b/simple (aarch64, sha256 83cbc9d14b6e6f11ab5603dcf24290ae2bb465be7018095bf75de7a01899061f, reltip 9906f8a2ea2). Pinned tree: release/1.0.0 4ded55ccda0.

Run: `SIMPLE_BINARY=<p4b> <p4b> test <spec>` under a 6 GB cgroup. 21 of 25 specs fail on P4b and pass on the Rust seed (bin/local/simple).
- 17 report "CRASHED: child died by signal 11 (exit 139)", "[simple-runtime] Fatal: SIGSEGV ... wild/null pointer".
- 4 (cs_command_sweep_system, gateway_draft_service_v1, scv_gateway_draft_process, scv_gateway_draft_sync_v1) report "Process exited with code 1" with 0 tests executed; their logs show "[simple-runtime][error] rejected invalid array handle before dereference; probable compiler/FFI ABI mismatch" followed by SIGSEGV, so same class.
- Passing on P4b: cs_smux_launcher (2/2), gateway_draft_client_v1 (3/3), cso_02 (4/4).

Minimal repro: `<p4b> test test/01_unit/app/llm_caret/cs_main_spec.spl` (seed: 31/31).

Also: "test-db lane reported an error (exit 139)" after each run.

**Caveat (coordinator, 2026-12-16):** the binary was hand-linked from reltip 9906f8a2ea2, 5,409 commits behind the pinned tree 4ded55ccda0, and the stdlib is read as source on every run. The "invalid array handle ... ABI mismatch" therefore most likely comes from a stale binary running against newer stdlib source, not from a self-hosted defect in this code. Re-run on an admitted aarch64 Stage 4 (todo 1445 / AC-12) before triaging or fixing; close this record if that run is clean.

## Update (2026-12-18, carbon-p0p1-L4, linux_aarch64)

Inspected `src/runtime/runtime_native.c:3890-3960` (`rt_core_as_array_checked` / `rt_core_report_invalid_array_once`) and tested the four named specs on admitted Stage 2 (`ae468adb008329f4bd9565dc688a898f47f1408dbe58122bb6ba6fd9c02a0282`) and `$SEED` (`0e0d70012002`) on `b161f5d1f84` (with Stage-2 HIR typecheck fixes in `process_ops.spl:3756` and `debug_state.spl:193`):

- `[simple-runtime][error] rejected invalid array handle before dereference` occurrences across all Stage-2 and Seed logs: **0**.
- SIGSEGV (exit 139) occurrences: **0**.
- `$STAGE2 test`: exits `2` (`CORE-E-OPTIONAL-TOOL`, slim-core lacks `simple_test_runner`).
- `$STAGE2 run --mode=interpreter`:
  - `test/01_unit/app/scv/gateway_draft_service_v1_spec.spl`: HIR completed in `173.7s` (`2,137,324 KiB` RSS), exited `1` on `unbound extern function: malloc` (slim-core interpreter lacks raw libc `malloc` binding).
  - `test/03_system/app/scv/feature/scv_gateway_draft_process_spec.spl`: HIR completed in `163.8s` (`1,714,828 KiB` RSS), exited `1` on `unbound extern function: malloc`.
  - `test/03_system/app/llm_caret/cs_command_sweep_system_spec.spl`: HIR completed in `99.3s` (`1,364,572 KiB` RSS), printed `cs command sweep`, timed out at `300s` spawning child `run`.
  - `test/01_unit/app/llm_caret/cs_main_spec.spl`: timed out at `300.45s` in HIR (`20/1387` modules, `8,449,104 KiB` RSS).
- `$STAGE2 run src/app/test_runner_new/main.spl test/01_unit/app/scv/gateway_draft_service_v1_spec.spl`: timed out at `90.31s` in parse (`942/1295` files, `2,238,976 KiB` RSS), 0 array-handle warnings.
- `$SEED test --no-db`: `gateway_draft_service_v1_spec.spl` PASS (`5/5`), `scv_gateway_draft_process_spec.spl` PASS (`6/6`); `cs_main_spec.spl` and `cs_command_sweep_system_spec.spl` fail on missing seed fn `sys_getpid`.

Remains `open` honestly awaiting a compiled Stage-4 `simple` / `simple_test_runner` run to execute these specs natively without slim-core interpreter missing-extern or HIR timeout limits.
