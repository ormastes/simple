# NFR Requirements — Pure Simple Runtime, Startup & Bootstrap

**Date:** 2026-12-10  
**Feature Slug:** `pure_simple_runtime_startup_bootstrap`  
**Feature Requirements:** [pure_simple_runtime_startup_bootstrap.md](../feature/pure_simple_runtime_startup_bootstrap.md)

---

## Non-Functional Requirements

- **NFR-PRSB-001 (Zero Legacy `rt_*` in Qualified `v2-pure-simple` Artifacts):** Qualified `v2-pure-simple` executables, libraries, SPKs, JIT tables, and active source shall contain `0` first-party `rt_*` definitions, aliases, imports, lookups, or private fallbacks.
- **NFR-PRSB-002 (Zero Allocation / Future Overhead on Core Fast Paths):** Low-level value/collection operations (`pure_array_len_v1`, spans, layout access) shall execute synchronously with `0` heap allocations and `0` future creations.
- **NFR-PRSB-003 (Zero Slim-Core Closure & Pack-Cycle Growth):** New runtime migration, provenance, startup selector, bootstrap, and perf-gate owners shall add `0` files to `src/app/cli/main.spl` closure (`<= 1669`) and `0` dependency cycles across the 16 packs in `config/build/carbon_lib_packs.sdn`.
- **NFR-PRSB-004 (Simultaneous Statistical Bound `UCB95 <= 1.000`):** Paired interleaved performance/memory cohorts (`n_pairs >= 10`) shall require simultaneous one-sided 95% upper confidence bounds `<= 1.000` against both frozen pre-migration and last-accepted baselines, plus adequate p95 tail verification, with zero tolerance bands for "equal".
- **NFR-PRSB-005 (Non-Compensating Resource Budgets & No Spy Contamination):** Any single failing, invalidated (e.g., `spy_enabled == true`, timeout, omitted work), or inconclusive resource gate shall block promotion without offsetting across speed, memory, or storage.
- **NFR-PRSB-006 (Zero Post-Phase-1 Foreign Interpreter Launches):** After Phase 1 (`phase1.sh` / `phase1.bat`), clean-room builds and CI lanes with foreign interpreters stripped from `PATH` shall record `0` forbidden interpreter invocations.
- **NFR-PRSB-007 (Audit & Hygiene Compliance):** All `.spl` changes shall pass `direct-env-runtime-guard.shs` (`0` raw `rt_env_get`/`rt_process_run` outside owners), `check-primitive-api-added.shs` (`0` added), `check-nil-option-reader-mix.shs`, `SPL-TAG-001`, and `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.
- **NFR-PRSB-008 (SPipe Manual & Negative-Control Rigor):** Every system spec suite shall achieve `GATE 100`, `SCAN 100`, `mirror=current`, and `0` blockers on `sspec-score-seed-lane.shs`, with negative controls (`missing_provider`, `forbidden_interpreter`, `naked_ret_leak`, `silent_no_write`, `slow_ucb95`, `oversized_bundle`) failing explicitly.
