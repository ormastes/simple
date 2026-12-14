# Non-Functional Requirements — Plan 4: Common Bootstrap on Linux (`release/1.0.0`)

**Date:** 2026-12-11 (KST)
**Feature Requirements:** [plan4_common_bootstrap_linux_carbon.md](../feature/plan4_common_bootstrap_linux_carbon.md)

---

## Measurable Non-Functional Requirements (`NFR-P4L-001`–`NFR-P4L-008`)

| ID | Category | Concrete Target | Verification Mechanism |
|---|---|---|---|
| **NFR-P4L-001** | **Memory & Cgroup Envelope** | Stage-2/3/4 build scopes run with `MemoryMax=64G` (`>= 31 GiB` tree floor per `tree-rss-policy.shs`); P4 tiny-spec tree RSS `<= 3.5 GiB` under `MemoryMax=24G MemorySwapMax=0` (`TODO 510`); native-build child pre-SCV cold init RSS `<= 1.0 GiB` (`windows_scv_inventory_cold_init_memory_2026-11-07`). | `systemd-run --user --scope` + `/proc/<pid>/status` `VmHWM` / cgroup `memory.peak` logs + `stage2_cli_build_worker_pricing_spec.spl`. |
| **NFR-P4L-002** | **Compile & Tool Latency Budgets** | Stage-2 `compiler_cli_build` `< 10,800 s` (cap `14,400 s`, `TODO 881`); warm SCV first native `.o` `<= 10 s` (`TODO 437`); per-module codegen `2–27 s` size-bound (`stage2_per_module_codegen_scales_with_closure_2026-11-02`); `rt_string_char_code_at` non-ASCII scan `< 3x` ASCII baseline (`O(n)`). | Timed stage logs + `first_object_latency_stage2_spec.spl` + `string_char_code_at_non_ascii_linear_spec.spl`. |
| **NFR-P4L-003** | **Cache Reuse & Amortization** | `<= 1` cold build per phase per wave; warm incremental rebuilds show non-zero `[NATIVE] cache hit:` or Carbon `RELINK_ONLY` receipts; isolated worktrees seed/point caches to `/tmp` to protect low `/` disk space. | Stage build logs + `.lib.sdn` `iface_digest` comparison + `df -h` telemetry. |
| **NFR-P4L-004** | **Carbon 16-Pack & Slim-Core Boundaries** | `16/16` Carbon packs valid with `0` dependency cycles; `CLI_MAIN_CLOSURE_CEILING <= 1669`; `DEFAULT_COMPOSITION_CLOSURE_CEILING <= 26`; `0` new `src/compiler/**` sync I/O sites; `0` new direct `rt_env_get`/`rt_process_run` violations. | `sh scripts/build/build-carbon-libs.shs --check-versions`, `slim_core_closure_ratchet_spec.spl`, `compiler-sync-io-audit.shs --check`, `direct-env-runtime-guard.shs`. |
| **NFR-P4L-005** | **Honest Self-Hosted Provenance** | `0` Rust-seed substitutions for Stage-2+ claims; every claimed runtime/test closure records positive execution (`executed > 0`, `failed == 0`) with exact producer SHA-256. | `scripts/check/lib/require-self-hosted.shs` (exit `2` on seed) + `simple test` summary counts. |
| **NFR-P4L-006** | **Protected Script & Tracker Integrity** | `fast-verify-bootstrap-scripts.shs` PASS; `check-bug-close-evidence.shs` PASS (`2` distinct existing `*_spec.spl` files per closed bug); `bug-db-shard.shs check` PASS; `check-sdn-crc32-sealed.shs` PASS; `0` `*_spec.spl` under `doc/06_spec/`. | Pre-push and CI ratchet scripts run once per wave before commit/push. |
| **NFR-P4L-007** | **Termination & Runaway Guard** | `<= 6` cumulative verify/fix cycles per record across worktrees/sessions; green checks verified at most once per session; `O(log N)` binary-split bisection on batched regressions. | `simple.plan4.row-closure/v1` cycle counter + session execution log. |
| **NFR-P4L-008** | **SDN-First Structured Telemetry** | All stage receipts, row-closure ledgers, and daily reconciliation tables serialize in `sdn_parse_strict_v1`-compliant SDN (`schema_version: 1`, `d.keys().len()`, quoted `:`/`=` strings); JSON is export-only. | `sdn_parse_strict_v1` parser verification. |
