# System Test Plan: BuildRunner Local Scheduler & Memory Pressure

## Traceability Matrix

| Req ID | Test Level | Spec File | Scenario |
| --- | --- | --- | --- |
| REQ-BLS-001 | Integration, System | `local_scheduler_daemon_multi_client_spec.spl`, `buildrunner_local_scheduler_spec.spl` | Singleton daemon ping/version, durable `leases.sdn` journal, crash recovery (live PID retained, dead PID reclaimed), stale generation rejection, idempotency keys. |
| REQ-BLS-002 | Unit, System | `local_scheduler_admission_spec.spl`, `buildrunner_local_scheduler_spec.spl` | CPU-bound workload saturates >= 90% of effective CPU slots; milli-CPU quota and external contention reduction without double-counting managed work. |
| REQ-BLS-003 | Unit, Integration, System | All 3 specs | 16-slot / 9 GiB free / 4 GiB remaining-growth -> 5 GiB residual -> 4 GiB 2-slot link + 1 GiB 1-slot compile; refuses starts that would breach host/cgroup/managed RAM limits. |
| REQ-BLS-004 | Unit, System | `local_scheduler_admission_spec.spl`, `buildrunner_local_scheduler_spec.spl` | Structural impossibility (`ADMIT_STRUCTURALLY_IMPOSSIBLE`), unknown/stale probe (`ADMIT_UNKNOWN_CAPACITY_WAIT`), limiting factor and lower-memory hint, legacy `build_runner_oversized_admission_check_v1`. |
| REQ-BLS-005 | Unit, Integration, System | All 3 specs | Multi-client weighted DRF fairness, background session weight throttling, heavy-link cap, output-lock exclusion, per-client cancel isolation. |
| REQ-BLS-006 | Unit, System | `local_scheduler_admission_spec.spl`, `buildrunner_local_scheduler_spec.spl` | Aged heavy link reservation blocks unverified small compiles; credible short backfill admitted when it finishes before blocker drain; aged link starts once blockers drain. |
| REQ-BLS-007 | Unit, System | `local_scheduler_admission_spec.spl`, `buildrunner_local_scheduler_spec.spl` | `Normal -> Constrained -> Drain -> Emergency -> Recovery -> Normal` transitions, hysteresis, 2s stable recovery window, single-victim reap-before-next-evict. |
| REQ-BLS-008 | Unit, System | `local_scheduler_admission_spec.spl`, `buildrunner_local_scheduler_spec.spl` | Nested parent-child grant subdivision & parent CPU slot lending without double-counting global RAM/CPU. |
| REQ-BLS-009 | Unit, System | `local_scheduler_admission_spec.spl`, `buildrunner_local_scheduler_spec.spl` | Bounded peak/duration history learning; forced-stop/OOM eviction raises lower-bound estimate floor. |
| REQ-BLS-010 | Integration, System | `local_scheduler_daemon_multi_client_spec.spl`, `buildrunner_local_scheduler_spec.spl` | Early-bootstrap CLI (`scheduler-grant`, `scheduler-status`, `scheduler-release`), `builder_cli_run_v1 --local-scheduler-dir`, and `resource_governor` peer reservation bridge. |

## Verification Gates

- Unit, integration, and SPipe system specs pass via `SIMPLE_LIB=src bin/local/simple test ... --mode=interpreter`.
- `spipe-docgen` generates `doc/06_spec/03_system/app/buildrunner/feature/buildrunner_local_scheduler_spec.md` with `0 stubs`.
- `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` pass.
- `find doc/06_spec -name '*_spec.spl' | wc -l` prints `0`.
- `simple-runtime native-build` compiles `src/app/buildrunner/main.spl` and `--help` succeeds.
