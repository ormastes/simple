# P4b hand-linked binary SIGSEGVs running most cs/orchestrator/scv specs (invalid array handle)

Status: VERIFICATION_PENDING (P1)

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

## Update (2026-12-19, carbon-lane-d, linux_aarch64)

Root-caused the three stacked failure mechanisms across the 2026-12-16 and 2026-12-18 runs and landed the remaining tip HIR interpreter per-module `EvalContext` caching fix (`c05bffe58d08613580f1165243a138089c9d80fa`):

1. **Stale 2026-12-16 P4b binary (`handlink-rel12-p4b/simple` `9906f8a2ea2`):** 5,409 commits behind `4ded55ccda0` reading newer stdlib source.
2. **2026-12-18 residual 27 `rejected invalid array handle before dereference` HIR warnings:** caused by `LexerState` transient-parse-scope arrays left installed in module globals after `_sffi_transient_array_scope_end()`, fixed in tree (`4c30f59675c`, `lexer_release_parse_source_globals()`, `core_lexer_release_parse_slots_v1()`, verified by `test/01_unit/compiler/frontend/lexer_state_take_install_spec.spl` `2/2` PASS). Audited all 6 post-scope reset hooks in `driver_end_transient_parse_scope()` (`src/compiler/80.driver/driver_source_parse_support.spl`).
3. **2026-12-18 `simple-p4 run test/01_unit/app/llm_caret/cs_main_spec.spl` 120s timeout / multi-GB RSS in pure-Simple HIR interpreter:** `InterpreterBackendImpl.module_context` (`src/compiler/70.backend/backend/interpreter_calls.spl`) constructed a fresh 16-Dict `EvalContext` on every cross-module call and struct probe, triggering 16 `rt_dict_copy` deep copies per call onto the no-free native heap. Cached `EvalContext` per `(Environment, owner.name)` with `owner.path` isolation, `cache_scope_binding` propagation, and `strict_mem`/`jit_dispatch` flag synchronization (`src/compiler/70.backend/backend/env.spl`, `interpreter.spl`, `interpreter_calls.spl`), plus direct `[u8]` UTF-8 encoding in `char_from_codepoint` (`src/lib/common/encoding/utf8.spl`). Also `CORE-E-OPTIONAL-TOOL` on `simple-p4 test` occurs only when Stage-5 `../essentials/simple_test_runner` is omitted alongside slim-core `bin/simple`.

Verification on fresh Dec 19 `linux_aarch64` seed (`/home/yoon/dev/wt-rel100-carbon/cargo-target-w1c/bootstrap/simple`, `sha256=13803b89e794234e1061cb5c211e8244e0a0e25c72c860d10ab4ec55f2d27ca3`) at `c05bffe58d08613580f1165243a138089c9d80fa` under `systemd-run --user --scope -p MemoryMax=6G`:
- `test/01_unit/compiler/backend/interpreter_module_context_cache_repro_spec.spl`: `2/2` PASS (`868,376 KiB` max RSS; 2,000 cross-module transitions build only 2 `EvalContext`s).
- `test/01_unit/compiler/backend/interpreter_module_context_cache_prevention_spec.spl`: `3/3` PASS (`823,664 KiB` max RSS).
- `test/01_unit/compiler/frontend/lexer_state_take_install_spec.spl`: `2/2` PASS (`529ms`).
- `test/01_unit/app/llm_caret/cs_main_spec.spl`: `31/31` PASS (`1,492,168 KiB` max RSS, `0` SIGSEGV, `0` invalid-array-handle lines).
- Sequential 26-spec `cs`/`cso`/`scv` sweep under `MemoryMax=6G`: **0 SIGSEGV** and **0 `rejected invalid array handle before dereference`** across all 26 runs; 24/26 specs pass (`19/19` unit specs including `gateway_draft_service_v1_spec.spl` `5/5` at `341,076 KiB`, plus `cso_05` `12/12`, `cso_06` `4/4`, `scv_gateway_draft_process_spec.spl` `6/6` at `341,536 KiB`, `scv_gateway_draft_store_v1_spec.spl` `17/17`, `scv_gateway_draft_sync_v1_spec.spl` `1/1`; the 2 child-spawning system/integration specs lack an installed `bin/release/aarch64-unknown-linux-gnu/simple` in the isolated worktree).

Transitioned to `verification_pending` awaiting rebuilt `linux_aarch64` Stage-4 P4b `simple` + `essentials/simple_test_runner` incorporating `c05bffe58d08613580f1165243a138089c9d80fa`.
