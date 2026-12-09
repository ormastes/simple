# System Test Plan: Cross-Process Physical-Memory Sharing for Carbon IR Caches

**Date:** 2026-12-08 (reconciled post-rebase onto `origin/release/1.0.0` `614996471ee`, merged PR #15374)
**Feature Slug:** `carbon_cross_process_ir_cache_sharing`
**Requirements:** [Feature](../../02_requirements/feature/carbon_cross_process_ir_cache_sharing.md) · [NFR](../../02_requirements/nfr/carbon_cross_process_ir_cache_sharing.md)
**Reconciled Acceptance Plan:** [p02_immutable_mapping.md](item5_pending/p02_immutable_mapping.md) (`I5-P02-AC01..08`)
**Target System Spec:** `test/03_system/app/compiler/feature/carbon_cross_process_ir_cache_sharing_spec.spl`
**Generated Manual Destination:** `doc/06_spec/03_system/app/compiler/feature/carbon_cross_process_ir_cache_sharing_spec.md`
*(Strict rule: NO `*_spec.spl` files may ever be placed under `doc/06_spec`.)*

---

## 1. SPipe Helper & Matcher Contract

### 1.1 Built-in SPipe Matchers Only
All assertions in `carbon_cross_process_ir_cache_sharing_spec.spl` and companion unit specs MUST use **built-in SPipe matchers only**:
- `to_equal`
- `to_be`
- `to_be_nil`
- `to_contain`
- `to_start_with`
- `to_end_with`
- `to_be_greater_than`
- `to_be_less_than`

### 1.2 Fail-Fast Placeholder Contract
Before each lane implements its target functions, temporary test stubs/checkers MUST fail fast via `assert(false)` or `fail("not implemented: <helper_name>")`.
- **Forbidden:** `pass_todo`, `expect(true).to_equal(true)`, empty `it` blocks, or silent `return true` stubs.

### 1.3 Manual-Facing `step("...")`, Setup, and Checker Helper Names
Define these exact shared helpers for the executable spec and generated manual:

| Helper Category | Exact Symbol / Call | Purpose |
|---|---|---|
| **Manual Step Labels** | `step("Publish immutable FPT2 and TLDRP1 slabs under atomic no-replace CAS")` | Documents slab sealing and SHA-256 trailer publication |
| | `step("Attach PersistentMappedFileViewV1 across concurrent worker processes via frozen_provider_mmap_port_live_v1")` | Documents multi-worker `MAP_SHARED` / `CreateFileMappingW` attach |
| | `step("Resolve imported declarations via ImporterBindingOverlayV1 with zero body loads")` | Documents zero-replica declaration lookup |
| | `step("Verify /proc/<pid>/smaps_rollup PSS reduction, mapped_cache > 0, and near-zero Private_Dirty")` | Documents physical memory sharing measurement |
| | `step("Reject truncated, corrupt-digest, and symlink-escaped slabs fail-closed")` | Documents corruption and `I5-P02` security boundary checks |
| | `step("Probe missing map_ro capability and confirm clean buffered fallback")` | Documents bootstrap transition gating |
| | `step("Execute POSIX fork COW workers or Windows persistent mapped worker pool")` | Documents dual-OS MIR lowering execution |
| | `step("Retire generation pins and assert zero leaked file descriptors or handles")` | Documents lifecycle cleanup and GC safety |
| **Setup Helpers** | `shm_setup_provider_corpus_v1(tmp_root, module_count, generation)` | Builds and seals `FPT2` + `TLDRP1` + `.spab` test corpus |
| | `shm_setup_worker_pool_v1(tmp_root, worker_count, slab_paths)` | Spawns POSIX `fork` or Windows persistent mapped workers |
| | `shm_setup_corrupt_slab_v1(tmp_root, mode)` | Creates truncated, bad-magic, bad-utf8, or tampered-SHA256 slab (`I5-P02-AC02..06`) |
| **Checker Helpers** | `shm_check_smaps_pss_budget_v1(pids, max_private_dirty_kib, min_reduction_pct)` | Reads `/proc/<pid>/smaps_rollup` (`Pss`, `Shared_Clean`, `Private_Dirty`) + `mapped_cache_kib` |
| | `shm_check_zero_body_loads_v1(overlay, expected_lookups)` | Verifies `ordinary_lookups == expected_lookups` and `inline_body_loads == 0` |
| | `shm_check_fail_closed_corrupt_v1(open_result, expected_err_prefix)` | Asserts corrupt slab fails closed and closes handles |
| | `shm_check_fd_no_leak_v1(before_fds, after_fds, open_cycles)` | Verifies `after_fds == before_fds` after N open/close cycles |
| | `shm_check_bootstrap_fallback_v1(capability_off_result, oracle_result)` | Verifies bit-identical semantic output when `map_ro` is disabled |

---

## 2. Scenario Matrix & Traceability

| Scenario ID | Requirement / NFR Mapping | Scenario Description | Expected SPipe Assertion (Built-in Matchers) |
|---|---|---|---|
| **SCN-SHM-01** | `REQ-SHM-FPT2`, `NFR-SHM-LAT` | Seal & publish `FPT2` + `TLDRP1` slabs; attach via `frozen_provider_mmap_port_live_v1()` / `tldr_pack_port_live_v1()` without heap `encoded_bytes` copy | `expect(attach_ms).to_be_less_than(150)`, `expect(lookup_us).to_be_less_than(50)` |
| **SCN-SHM-02** | `REQ-SHM-TLDR`, `REQ-SHM-DRIVER` | `CompilerDriver` (`pack_manifest.sdn`) + `driver_unit_tldr_imports_v1` + `50.mir` (`MirLowering.prescan_frozen_provider_modules_v1` / `query_frozen_provider_layout_v1`) resolve 260-module closure imports via `TLDRP1` + `FPT2` + `ImporterBindingOverlayV1` | `expect(zb.ok).to_equal(true)`, `expect(zb.ordinary_lookups).to_be_greater_than(0)`, `expect(overlay.inline_body_loads).to_equal(0)`, `expect(replicated_rows_avoided).to_be_greater_than(100000)` |
| **SCN-SHM-03** | `NFR-SHM-PSS`, `NFR-SHM-PD` | 8 concurrent workers map identical `FPT2`/`TLDRP1`/`.spab` slabs; read `/proc/<pid>/smaps_rollup` + `/proc/<pid>/smaps` | `expect(pss_reduction_pct).to_be_greater_than(69)` (integer `>= 70%`), `expect(mapped_private_dirty_kib).to_be_less_than(1025)` (integer `<= 1024 KiB`), `expect(mapped_cache_kib).to_be_greater_than(0)` |
| **SCN-SHM-04** | `REQ-SHM-PARSE` | `ParseSessionRegistryV1` + `parse_session_pool_port_live_v1()` + `.spab` pack slab (coordinated with `REV-02` `FileAstV1`) switches interleaved parser tasks with zero foreign resets | `expect(reg.blocked_foreign_resets).to_equal(0)` |
| **SCN-SHM-05** | `REQ-SHM-FORK`, `REQ-SHM-WIN` | POSIX `SIMPLE_MIR_FORK_WORKERS=N` post-mono COW + `SIMPLE_BATCH_MIR_RECLAIM=1`; Windows persistent worker pool attaches `CreateFileMappingW` slabs (`rt_fork_shared_heap_v1 == -3` fallback) | `expect(build_exit_code).to_equal(0)`, `expect(counters.live_mir_modules).to_equal(0)` |
| **SCN-SHM-06** | `NFR-SHM-CGROUP`, `NFR-SHM-SDN` | Stage-3 260-module `test_runner_new` build under `systemd-run` cgroup v2 `MemoryAccounting=yes` validated by `memory_qualification_receipt_v1.spl` (`peer-qualification-v2`) | `expect(cgroup_peak_mib).to_be_less_than(6145)` (integer `<= 6144 MiB`), `expect(verdict.overall_verdict).to_equal("pass")` |
| **SCN-SHM-07** | `REQ-SHM-SAFE`, `NFR-SHM-FD` | Truncated, bad-magic, invalid-UTF8, tampered-SHA256, and symlink-escaped slabs fail closed (`FPT2`/`TLDRP1` return `"truncated-or-out-of-bounds"`; existing `FPT1` returns `"truncated-header"` / `"fpt1-too-small"`; satisfies `I5-P02-AC01..08`); 100 open/close cycles leak 0 fds | `expect(fpt2_corrupt_err).to_start_with("truncated-or-")`, `expect(fpt1_corrupt_err).to_equal("truncated-header")`, `expect(after_fds).to_equal(before_fds)` |
| **SCN-SHM-08** | `REQ-SHM-BOOT` | `SIMPLE_IR_SHM=0` / missing `map_ro` capability falls back to buffered `hir_unit_import_interface_load_v1` with identical output | `expect(fallback_digest).to_equal(shm_digest)` |

---

## 3. Qualification Gate Execution Commands

1. Unit & System SPipe specs:
   - `bin/simple test test/01_unit/compiler/memory/frozen_provider_table_spec.spl`
   - `bin/simple test test/01_unit/compiler/driver/driver_frozen_provider_bridge_spec.spl`
   - `bin/simple test test/01_unit/compiler/cache/rev02_frozen_file_ast_codec_spec.spl`
   - `bin/simple test test/03_system/app/compiler/feature/carbon_cross_process_ir_cache_sharing_spec.spl`
2. Existing & Extended Perf / Cgroup v2 Memory Gates (`test/05_perf/compiler/memory/`):
   - `sh test/05_perf/compiler/memory/carbon_memory_qualification_gate.shs --selftest`
   - `sh test/05_perf/compiler/memory/check_carbon_memory_improvement.shs --selftest`
   - `sh test/05_perf/compiler/memory/check_carbon_memory_improvement.shs --run --stage2 <stage2_bin>`
   - `sh test/05_perf/compiler/memory/carbon_memory_qualification_gate.shs --receipt <peer_qual_v2.sdn>`
3. Mandatory Repo Audits:
   - `sh scripts/audit/direct-env-runtime-guard.shs --working`
   - `find doc/06_spec -name '*_spec.spl' | wc -l` (must print `0`)
