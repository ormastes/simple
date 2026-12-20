# Agent Task Breakdown — SimpleOS P2–P3 Advanced Desktop, Storage & Server Roles (Carbon Plan)

**Date:** 2026-12-20 (KST)  
**Target Branch:** `release/1.0.0`  
**Source Plan:** `doc/03_plan/os/simpleos/simpleos_p2_p3_advanced_desktop_server.md`  
**Sidecar Lanes:** 4 parallel `self` execution subagents in isolated git worktrees with zero source file overlap (`p2-desktop`, `p2-server`, `p3-desktop`, `p3-infra`), launched after Wave A froze the shared §3.2–§3.3 contract (`extension_job_journal.spl`).  
**Merge Owner:** Primary session + per-lane exact-head PR review & `--admin --merge` onto `release/1.0.0`.  
**Final Reviewer:** Exact-head `gh pr diff`, `direct-env-runtime-guard`, `numbered-artifact-guard`, `check-primitive-api-added`, `build-carbon-libs.shs --check-versions`, `spipe_docgen` (0 stubs), and `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.

## Frozen Shared Interfaces (Wave A — PR #18800)

- `src/os/services/extension_job_journal.spl`:
  - `JobEffect` (`NoneEffect`, `Confirmed`, `Partial`, `Unknown`)
  - `JobStatus` (`Staged`, `Running`, `Canceled`, `Completed`, `Conflict`, `UnknownOutcome`)
  - `JobKey`, `JobPrecondition`, `JobProgress`, `DurableJobRecord`, `JobSubmitResult`, `DurableJobJournal`
  - `HardwareDataPathGrant`, `GrantReserveResult`, `QuiesceResult`, `HardwareDataPathBroker`
- `scripts/check/check-simpleos-arm64-virtio-fat32-persistence.shs`:
  - `fat32_put_file` / `fat32_get_file` (`mcopy` when present; deterministic Python FAT32 BPB+FSInfo fallback when absent) + `-serial file:` non-TTY fix.

## Parallel Wave Execution Schedule

| Wave / Lane | PR | Branch | Merge Commit | Modules Added | Exit Gate |
|---|---|---|---|---|---|
| Wave A · Contract & FAT32 Unblock | **#18800** | `work/rel100-simpleos-p2p3-wave-a` | `ec019140258` (head) | `extension_job_journal.spl`, P2–P3 plan, FAT32 QEMU script | Live QEMU 4/4 boots PASS, 5/5 unit PASS |
| Lane 1 · P2 Desktop (D21–D27) | **#18804** | `work/rel100-simpleos-p2-desktop` | `acc4172e401` | `spooler_service`, `color_profile_service`, `media_pipeline_service`, `conferencing_remote_service`, `firmware_update_service` | 10/10 unit + 1/1 SPipe + docgen 1/1 (0 stubs) |
| Lane 2 · P2 Server (S21–S28) | **#18802** | `work/rel100-simpleos-p2-server` | `dc22f7d8b5f` | `reverse_proxy_service`, `pooled_volume_service`, `replication_protocol`, `object_file_gateway`, `ha_quorum_service`, `enterprise_ops_service` | 6/6 unit + 1/1 SPipe + docgen 1/1 (0 stubs) |
| Lane 3 · P3 Desktop & HW (D31–D35) | **#18803** | `work/rel100-simpleos-p3-desktop-hw` | `0c4807fa30a` | `app_compat_worker`, `gaming_input_service`, `dock_peripheral_service`, `board_accelerator_matrix`, `workstation_render_service` | 5/5 unit + 2/2 SPipe + docgen 1/1 (0 stubs) |
| Lane 4 · P3 Infra & Virt (S31–S37) | **#18805** | `work/rel100-simpleos-p3-infra-virt` | `136feed0cde` | `storage_fabric_service`, `distributed_storage_service`, `native_hypervisor_service`, `vm_migration_service`, `fleet_site_recovery_service` | 11/11 unit + 1/1 SPipe + docgen 1/1 (0 stubs) |
| Wave E · Closure Report | pending | `work/rel100-simpleos-p2p3-closure` | current PR | Carbon task breakdown, `state.md`, qualification report | Carbon check + staged guards PASS |
