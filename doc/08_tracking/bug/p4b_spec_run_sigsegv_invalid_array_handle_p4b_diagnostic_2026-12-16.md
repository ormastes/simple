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
