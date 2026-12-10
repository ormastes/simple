# System Test Plan — Pure Simple Runtime, Startup & Bootstrap (Carbon)

**Date:** 2026-12-10 (synchronized 2026-12-11 KST)  
**Feature Slug:** `pure_simple_runtime_startup_bootstrap`  
**Source Decision Plan:** [pure_simple_runtime_startup_bootstrap_plan_2026-12-10.md](../release/1.0.0/pure_simple_runtime_startup_bootstrap_plan_2026-12-10.md)  
**Carbon Replan:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md)  
**Carbon Architecture v1:** [pure_simple_runtime_startup_bootstrap_carbon_v1.md](../../04_architecture/runtime/pure_simple_runtime_startup_bootstrap_carbon_v1.md)  
**Carbon Detail Design:** [pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md](../../05_design/runtime/pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md)

**Planned Executable SPipe Targets (execution waves):**
- `test/03_system/runtime/pure_simple_runtime_owner_and_abi_spec.spl`
- `test/03_system/runtime/pure_simple_startup_and_crt_spec.spl`
- `test/03_system/app/bootstrap/genuine_shs_bootstrap_and_supervisor_spec.spl`
- `test/03_system/runtime/pure_simple_dual_effect_and_perf_gate_spec.spl`

**Planned Generated Manual Targets (generated from executable specs in execution waves):**
- `doc/06_spec/03_system/runtime/pure_simple_runtime_owner_and_abi_spec.md`
- `doc/06_spec/03_system/runtime/pure_simple_startup_and_crt_spec.md`
- `doc/06_spec/03_system/app/bootstrap/genuine_shs_bootstrap_and_supervisor_spec.md`
- `doc/06_spec/03_system/runtime/pure_simple_dual_effect_and_perf_gate_spec.md`

---

## 1. Built-In SPipe Matchers & Layout Rules

All future SPipe assertions MUST use ONLY built-in SPipe matchers:
`to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`.
No `pass_todo`, no dummy `expect(true).to_equal(true)`, and zero `*_spec.spl` files under `doc/06_spec/`.

---

## 2. System Scenario & Traceability Matrix (`PRSB-SYS-01`–`PRSB-SYS-12`)

| Scenario ID | Plan Milestone / Section | Steps & Real Assertions | Expected Evidence / Target Spec |
|---|---|---|---|
| `PRSB-SYS-01` | M0 · Negative controls | Seed (a) missing runtime family provider, (b) forbidden child interpreter (`sh -c` / `python3`) in build tree, (c) synthetic slow path (`> 1.000` UCB95), and (d) larger bundle; verify every respective gate rejects with explicit non-zero status and diagnostic code. | `pure_simple_runtime_owner_and_abi_spec.spl` + `pure_simple_dual_effect_and_perf_gate_spec.spl` |
| `PRSB-SYS-02` | M1 · Pilot 1 (`rt_array_len`) | Link candidate with `--runtime-owner=simple` family policy (`pure_array`); verify valid & invalid array inputs match C/Rust semantics across interpreter, Cranelift JIT, and LLVM AOT, `simple.dense.array_len` fast path performs `0` allocations/futures, and `simple-runtime-provenance/v1` shows zero legacy `rt_array_len` relocation. | `pure_simple_runtime_owner_and_abi_spec.spl` |
| `PRSB-SYS-03` | M1 · Pilot 2 (Linux x86_64 startup) | Build Linux x86_64 executable via `@naked` `start.spl` + pure-Simple `crt_common`; verify entry address, `objdump` disassembly (no compiler prologue or `ret`), `check-naked-no-prologue.shs`, `argv`/init-before-main/reverse-fini order, and exact exit status; verify injected `ret` fails. | `pure_simple_startup_and_crt_spec.spl` |
| `PRSB-SYS-04` | M1/M3 · Cross-target & Windows x64/MSVC RC | Cross-build Windows Arm64 on Linux host with poisoned host default and Linux x86_64 on Windows host; verify `TargetHIR` selects target entry (`NativeEntryObjectV2`) and rejects wrong-target cached objects; qualify Windows x64/MSVC PE RVA, Unicode argv, TLS, x64 shadow space, unwind, and DLL attach/detach on Windows. | `pure_simple_startup_and_crt_spec.spl` |
| `PRSB-SYS-05` | M1/M2 · Pilot 3 (Phase 1 & SOSIX supervisor) | Run `phase1.sh`, `phase1.bat` (spaces/Unicode/quotes/empty args, no MSYS/Git Bash/Python/PowerShell), and `shs scripts/bootstrap/phase1.shs`; verify external-trust-anchor rejects missing/corrupted/wrong-arch seed; spawn runaway grandchild under `ProcessSessionSupervisorV1` and verify reaping, exit code, and whole-tree memory. | `genuine_shs_bootstrap_and_supervisor_spec.spl` |
| `PRSB-SYS-06` | M2 · Genuine SHS P2–P7 & fixed-point | Execute `shs scripts/bootstrap/bootstrap.shs --full --product=all` dispatching compiled Simple P2–P7 modules in clean offline kit; compare two clean build roots using identical config (never P3 vs P4) and verify matching normalized unsigned payloads. | `genuine_shs_bootstrap_and_supervisor_spec.spl` |
| `PRSB-SYS-07` | M3 · Memory & cross-owner boundary | Exercise zero-size, large, aligned, overflow, OOM, borrowed-buffer, leak, contention, and teardown tests under `ownership_mem`; verify mixing incompatible C/Rust alloc with Simple free fails before link. | `pure_simple_runtime_owner_and_abi_spec.spl` |
| `PRSB-SYS-08` | M3 · Separate-artifact `read_only_file_view` | Compile old (`c`/`rust`) and candidate (`simple`) into two separate artifacts from identical snapshot; verify descriptor pinning, `O_NOFOLLOW`, `MAP_SHARED`, rename/unlink/EINTR errors, and sentinel-vs-raise alignment via out-of-band OS probes; verify silent-no-write mock fails. | `pure_simple_dual_effect_and_perf_gate_spec.spl` |
| `PRSB-SYS-09` | M3 · Clean-room CI & script retirement | Run CI/build/test lane with `sh`, `bash`, `python*`, `perl`, `pwsh`, `node` removed from `PATH` and process-tree audit enabled; verify `0` forbidden interpreter launches after Phase 1 and `bootstrap_protected_scripts.sdn` matches live files. | `genuine_shs_bootstrap_and_supervisor_spec.spl` |
| `PRSB-SYS-10` | M4 · `v2-pure-simple` ABI cutover & rollback | Verify `0` `rt_*` symbols/imports/lookups in `v2-pure-simple` binaries, libraries, SPKs, JIT ledgers, and active source; verify loader rejects `v1` binary/plugin with required-generation message; verify clean SDK project create/build/test/package, upgrade, and rollback without duplicate runtimes. | `pure_simple_runtime_owner_and_abi_spec.spl` |
| `PRSB-SYS-11` | M5 · Dual-baseline perf/memory/storage gates | Run interleaved paired cohorts against both frozen pre-migration and last-accepted baselines with Spy disabled; verify `UCB95 <= 1.000` (inverse for throughput), p95 tail, whole-tree cgroup/Job Object memory, and shipped/installed/cache byte caps without cross-gate offsetting. | `pure_simple_dual_effect_and_perf_gate_spec.spl` |
| `PRSB-SYS-12` | M5 · Traceability & doc invariants | Verify Requirement -> Carbon Replan -> Design -> SSpec -> Receipt navigability, `find doc/06_spec -name '*_spec.spl' | wc -l == 0`, `build-carbon-libs.shs --check-versions` PASS (`0` cycles), and `direct-env-runtime-guard.shs` PASS. | All 4 suites + repo audit gates |
