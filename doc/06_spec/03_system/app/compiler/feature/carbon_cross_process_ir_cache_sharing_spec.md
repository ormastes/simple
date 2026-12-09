# System Acceptance Manual — Cross-Process Physical-Memory Sharing for Carbon IR Caches

**Feature Slug:** `carbon_cross_process_ir_cache_sharing`  
**Requirements:** `REQ-SHM-FPT2`, `REQ-SHM-TLDR`, `REQ-SHM-DRIVER`, `REQ-SHM-PARSE`, `REQ-SHM-FORK`, `REQ-SHM-WIN`, `REQ-SHM-SAFE`, `REQ-SHM-BOOT`  
**NFR Targets:** `NFR-SHM-CGROUP`, `NFR-SHM-PSS`, `NFR-SHM-PD`, `NFR-SHM-LAT`, `NFR-SHM-FD`, `NFR-SHM-SDN`  
**Executable SSpec:** [carbon_cross_process_ir_cache_sharing_spec.spl](../../../../../../test/03_system/app/compiler/feature/carbon_cross_process_ir_cache_sharing_spec.spl)  
**Helpers:** [carbon_cross_process_ir_cache_sharing_helpers.spl](../../../../../../test/03_system/app/compiler/feature/carbon_cross_process_ir_cache_sharing_helpers.spl)  
**Qualification Gate:** [carbon_memory_qualification_gate.shs](../../../../../../test/05_perf/compiler/memory/carbon_memory_qualification_gate.shs) · [check_carbon_memory_improvement.shs](../../../../../../test/05_perf/compiler/memory/check_carbon_memory_improvement.shs)  
**Execution Status (2026-12-09):** **PASS** (`8 total, 8 passed, 0 failed` in `1m43s` via release runner; live multi-worker `FPT2`/`TLDRP1`/`.spab` `MAP_SHARED` `smaps_rollup` + `smaps` measured `84%` 8-worker PSS reduction, `16,384 KiB` `mapped_cache_kib`, `0 KiB` mapped `Private_Dirty` / `416 KiB` process-wide `Private_Dirty`, `0 ms` warm attach, `7 µs` p95 lookup, `0` leaked FDs; Stage-3 live cgroup run on the pinned Dec-6 `STAGE2_BIN` records honest `stage3_live_status: "unavailable"` with `stage3_unavailable_reason: "stage2-binary-predates-ir-shm-15560"`).

---

### Standalone Operator Execution

```bash
# 1. Perf & physical-sharing measurement gates:
sh test/05_perf/compiler/memory/carbon_memory_qualification_gate.shs --selftest
sh test/05_perf/compiler/memory/check_carbon_memory_improvement.shs --selftest
sh test/05_perf/compiler/memory/check_carbon_memory_improvement.shs --run [--stage2 <stage2_bin>]

# 2. Full SPipe system acceptance suite (isolated cache):
_tmp=$(mktemp -d /tmp/shm-spipe-XXXXXX)
SIMPLE_LIB="$PWD/src" SIMPLE_CACHE="$_tmp/cache" XDG_CACHE_HOME="$_tmp/xdg" \
  "$SIMPLE_RUNNER_BIN" test --no-session-daemon \
  test/03_system/app/compiler/feature/carbon_cross_process_ir_cache_sharing_spec.spl
rm -rf "$_tmp"
```

---

## Operator Runbook & Frozen `step(...)` Sequence

### Scenario `SCN-SHM-01` — `FPT2` + `TLDRP1` Slab Sealing, Zero-Copy Attach & Lookup Latency (`REQ-SHM-FPT2`, `NFR-SHM-LAT`)

1. **`step("Publish immutable FPT2 and TLDRP1 slabs under atomic no-replace CAS")`** (`shm_setup_provider_corpus_v1`):
   - Project 12 provider `HirModule`s through `driver_frozen_provider_project_hir_to_fpt2_v1`, encode a 64-byte-aligned `FPT2` pack slab (`frozen_provider_fpt2_encode_pack_v1`), and publish via `file_publish_noreplace_raw`.
   - Seal a companion `TLDRP1` pack index (`tldr_pack_seal_v1`) and `.spabpack` (`flat_packed_pack_encode_v1`).
2. **`step("Attach PersistentMappedFileViewV1 across concurrent worker processes via frozen_provider_mmap_port_live_v1")`**:
   - Attach `FPT2` via `frozen_provider_mmap_port_live_v1()` + `frozen_provider_fpt2_attach_artifact_v1` (with buffered fallback only when `driver_frozen_provider_probe_capability_v1` reports `!map_ro_capable`) and verify `encoded_bytes.len() == 0`, `rows.len() == 0`, `format_version == 2`, `module_count == 12`, `decl_row_count == 36`, magic `FPT2`, and 64-byte SHA-256 trailer parity.
   - Open `TLDRP1` via `tldr_pack_port_live_v1()` + `tldr_pack_open_mmap_v1` (`mapped == true`, `bytes.len() == 0`), look up `pkg.mod_5`, and detach cleanly (`shm_active_map_handle_count_v1() == 0`).
   - Verify native `runtime_file_view.c` (`MAP_SHARED`) attach (`attach_ms < 150`, observed `0 ms`) and p95 mapped lookup (`lookup_p95_us < 50`, observed `7 µs`).

---

### Scenario `SCN-SHM-02` — 260-Module Closure Resolution via `TLDRP1` + `FPT2` + `50.mir` (`REQ-SHM-TLDR`, `REQ-SHM-DRIVER`)

3. **`step("Resolve imported declarations via ImporterBindingOverlayV1 with zero body loads")`** (`shm_check_zero_body_loads_v1`):
   - Attach a 400-row (20 providers × 20 declarations) `FPT2` interface-HIR pack via `driver_frozen_provider_attach_fpt2_slab_v1`.
   - Plan non-picked imports from `TLDRP1` via `unit_tldr_open_packs_with_port_v1` and `unit_tldr_plan_with_packs_v1` (`import_hir_lowered == 0`, `summaries > 0`).
   - Bind importer `HirModule`s via `driver_frozen_provider_bind_fpt2_importer_v1`, query struct header/field layouts via `driver_pipeline_build_fpt2_mir_port_v1` + `mir_frozen_provider_port_lookup_layout_v1` (`header_size == 16`, `field_names.len() == 2`), verify `MirLowering.prescan_frozen_provider_modules_v1`, verify `CompilerDriver.ensure_ir_shm_configured_v1` + `pack_manifest.sdn` + `win_shm_discover_pack_files_v1`, and assert `ordinary_lookups == 2` (`expected_lookups > 0`), `inline_body_loads == 0`, and `replicated_rows_avoided > 100000` (`103,600` rows avoided across 260 importers).

---

### Scenario `SCN-SHM-03` — 8-Worker Live `MAP_SHARED` `/proc/<pid>/smaps_rollup` & `/proc/<pid>/smaps` (`NFR-SHM-PSS`, `NFR-SHM-PD`)

4. **`step("Verify /proc/<pid>/smaps_rollup PSS reduction, mapped_cache > 0, and near-zero Private_Dirty")`** (`shm_setup_worker_pool_v1`, `shm_check_smaps_pss_budget_v1`):
   - Spawn 8 private-heap baseline workers vs 8 live `MAP_SHARED` workers mapping real `FPT2` + `TLDRP1` + `.spabpack` slabs via `runtime_file_view.c` (`rt_file_view_open_beneath_no_follow_v1`, `rt_file_view_map_ro_open_v1`).
   - Sample live `/proc/<pid>/smaps_rollup` and `/proc/<pid>/smaps` across all 8 workers before retiring the pool (`shm_retire_worker_pool_v1`).
   - Assert `pss_reduction_pct >= 70` (`84%` observed: `131,648 KiB` baseline -> `20,664 KiB` shared), `mapped_cache_kib > 0` (`16,384 KiB` observed), `mapped_private_dirty_kib <= 1024` (`0 KiB` on mapped slab VMAs, `416 KiB` process-wide `Private_Dirty` across 8 workers).

---

### Scenario `SCN-SHM-04` — Interleaved `ParseSessionRegistryV1` + `SPAB_PACK_V1` Ownership (`REQ-SHM-PARSE`)

- Attach `SPAB_PACK_V1` onto `ParseSessionRegistryV1` backed by `parse_session_pool_port_live_v1()` (`parse_session_attach_spab_pack_view_v1`), verify a `.spabpack` lookup hit (`parse_session_lookup_spab_pack_v1`), start `task-a`, yield cleanly when `task-b` enters (`parse_session_begin_task_v1`), resume `task-a` (`parse_session_resume_task_v1`), verify `parse_session_reset_guard_v1` permits the owner, retire both tasks, and close pack views (`blocked_foreign_resets == 0`).

---

### Scenario `SCN-SHM-05` — POSIX Fork COW Calibration & Windows Persistent Mapped Worker Pool (`REQ-SHM-FORK`, `REQ-SHM-WIN`)

5. **`step("Execute POSIX fork COW workers or Windows persistent mapped worker pool")`**:
   - Verify `native_mir_fork_child_kb_calibrated_v1("", true) == 4194304`, `mir_shard_hir_residency_refusal_with_shm_v1(..., true) == ""`, `SIMPLE_BATCH_MIR_RECLAIM=1`, and `driver_pipeline_lto_retirement_gate_ready_v1` with `live_mir_modules == 0`.
   - Verify `win_shm_handle_fork_result_v1(-3, true, true) == FallbackToWinPersistentPool`, `win_shm_pool_select_mode_v1(...) == WinPersistentPool`, persistent worker task execution (`win_shm_worker_execute_task_v1`, `exit_code == 0`, `live_mir_modules == 0`), and full pin/view retirement (`win_shm_worker_cache_pin_count_v1 == 0`).

---

### Scenario `SCN-SHM-06` — Perf Gates & `peer-qualification-v2` Receipt Adjudication (`NFR-SHM-CGROUP`, `NFR-SHM-SDN`)

- Run `check_carbon_memory_improvement.shs --run` and feed measured SHM telemetry into `adjudicate_shm_cache_memory_v1` (`memory_qualification_receipt_v1.spl`).
- When a post-`#15560` Stage-3 binary + `systemd-run --user` cgroup v2 measurement is available, verify `cgroup_peak_mib <= 6144` (`<= 6144 MiB`) and `overall_verdict == "pass"`; when running on the Dec-6 `STAGE2_BIN` predating `#15560`, preserve honest `stage3_live_status: "unavailable"` (`stage3_unavailable_reason: "stage2-binary-predates-ir-shm-15560"`) alongside strict passing `shared_mapping_verdict`, `latency_verdict`, and `safety_verdict`.
- Emit extended `peer-qualification-v2` SDN via `shm_cache_memory_to_peer_v2_sdn_v1` and validate with `carbon_memory_qualification_gate.shs --receipt <file> --require-shm`.

---

### Scenario `SCN-SHM-07` — Fail-Closed Corruption, Symlink Rejection & Zero FD/Handle Leaks (`REQ-SHM-SAFE`, `NFR-SHM-FD`)

6. **`step("Reject truncated, corrupt-digest, and symlink-escaped slabs fail-closed")`** (`shm_setup_corrupt_slab_v1`, `shm_check_fail_closed_corrupt_v1`):
   - Verify truncated `FPT2` returns `"truncated-or-out-of-bounds"`, bad magic returns `"fpt1-bad-magic"`, tampered SHA-256 trailer returns `"content-digest-mismatch"`, invalid UTF-8 with a re-signed SHA-256 trailer fails closed with `"invalid-utf8-span"`, `FPT1` truncation preserves `"truncated-header"` (in-memory) and `"fpt1-too-small"` (on-disk), truncated `TLDRP1` returns `"truncated-or-out-of-bounds"`, and symlink escapes are rejected both in Simple (`file_is_regular_no_follow`) and C `rt_file_view_open_beneath_no_follow_v1` (`open_code < 0`).
7. **`step("Retire generation pins and assert zero leaked file descriptors or handles")`** (`shm_check_fd_no_leak_v1`):
   - Acquire and retire `ProviderPinLeaseV1`, detach mapped handles, verify `after_fds == before_fds` across 100 open/map/close cycles in `/proc/self/fd`, and assert `shm_active_map_handle_count_v1() == 0`.

---

### Scenario `SCN-SHM-08` — Bootstrap Capability Probe & Semantic Parity Fallback (`REQ-SHM-BOOT`)

8. **`step("Probe missing map_ro capability and confirm clean buffered fallback")`** (`shm_check_bootstrap_fallback_v1`):
   - Probe `driver_frozen_provider_probe_capability_v1` with an unbacked `mapping_unsupported` port (`map_ro_capable == false`, `used_fallback == true`, `reason == "map-ro-unavailable"`).
   - Attach the same sealed `FPT2` slab through both `map_ro`-enabled and `mapping_unsupported` fallback paths (`driver_frozen_provider_attach_fpt2_slab_v1`) and verify `fallback_digest == shm_digest`.

---

## Observed Measurements Summary (2026-12-08)

| Gate / Metric | Target | Observed Value | Status |
|---|---|---|---|
| `check_carbon_memory_improvement.shs --run` (`8w` PSS reduction) | `>= 70%` | `84%` (`131,648 -> 20,664 KiB`) | PASS |
| Mapped `.fpt2`/`.tldrp1`/`.spab` `mapped_cache_kib` | `> 0 KiB` | `16,384 KiB` | PASS |
| Mapped slab `Private_Dirty` / 8w process `Private_Dirty` | `<= 1024 KiB` | `0 KiB` (slab VMAs) / `416 KiB` (total) | PASS |
| Warm slab attach latency | `<= 150 ms` | `0 ms` | PASS |
| Hot `u32`/`u64` mapped lookup p95 | `< 50 µs` | `7 µs` | PASS |
| 100-cycle `/proc/self/fd` leak check | `0` leaks | `0` | PASS |
| `carbon_memory_qualification_gate.shs --selftest` | PASS | PASS (`6` base + `12` SHM fixtures) | PASS |
| Stage-3 260-mod cgroup (`--stage2` Dec-6 binary) | `<= 6144 MiB` | `null` (`stage2-binary-predates-ir-shm-15560`) | UNAVAILABLE (honest provenance) |
| SPipe `SCN-SHM-01..08` | `8/8` PASS | `8/8` PASS (`1m43s`) | PASS |
