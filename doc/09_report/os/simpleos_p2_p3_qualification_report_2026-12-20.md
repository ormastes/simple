# SimpleOS P2–P3 Qualification Report (release/1.0.0)

**Date:** 2026-12-20  
**Plan:** `doc/03_plan/os/simpleos/simpleos_p2_p3_advanced_desktop_server.md`  
**Carbon Plan:** `doc/03_plan/agent_tasks/simpleos_p2_p3_advanced_carbon.md`  
**Host / Runtime:** `thor` (`aarch64-unknown-linux-gnu`), `bin/local/simple` (Rust bootstrap seed `1.0.0-rc.1`; **seed-interpreter diagnostic, MC/DC absent**), QEMU `8.2.2` (`~/.local/simpleos-tools/bin/`)

## 1. Missing-Tool Unblock (LIVE QEMU PASS on `thor`)

`scripts/check/check-simpleos-arm64-virtio-fat32-persistence.shs` previously exited `127` on `thor` because `mcopy` (`mtools`) was not installed, and non-TTY `-serial stdio` hung QEMU 8.2.2.
- Added `fat32_put_file` / `fat32_get_file` preferring `mcopy` when present and falling back to a deterministic Python FAT32 BPB+FSInfo root-directory reader/writer when absent.
- Switched QEMU serial output from `-serial stdio` to `-serial file:"$log"`.
- **LIVE QEMU result on `thor` (exit 0, 4/4 boots):**
  - `FAT32_SYNC_OWNER_OK`, `FAT32_SMALL_QUEUE_REJECTED`, `FAT32_PERSIST_FLUSH_OK`
  - `FAT32_SYNC_OWNER_OK`, `FAT32_SMALL_QUEUE_REJECTED`, `FAT32_PERSIST_REBOOT_OK`
  - `FAT32_SYNC_OWNER_OK`, `FAT32_SMALL_QUEUE_REJECTED`, `FAT32_READONLY_OK`
  - `FAT32_SYNC_OWNER_OK`, `FAT32_SMALL_QUEUE_REJECTED`, `FAT32_FLUSH_IO_ERROR`
  - `PASS — ARM64 VirtIO FAT32 flushed sector update persisted across QEMU boots`

## 2. Merged Pull Requests on `release/1.0.0`

| Wave / Lane | PR | Feature Commit | Merge Commit | Modules |
|---|---|---|---|---|
| Wave A · Contract & FAT32 Unblock | **#18800** | `ec019140258` | merged on `release/1.0.0` | `extension_job_journal.spl` (435L), P2–P3 plan, FAT32 QEMU script |
| Lane 1 · P2 Desktop (D21–D27) | **#18804** | `cd1321b6832` | `acc4172e401086867cb876b8f41ef387614be5bf` | `spooler_service` (592L), `color_profile_service` (380L), `media_pipeline_service` (481L), `conferencing_remote_service` (389L), `firmware_update_service` (295L) |
| Lane 2 · P2 Server & Storage (S21–S28) | **#18802** | `a5b465ea65a` | `dc22f7d8b5fabfd4a629be910d053c257d5b7bbd` | `reverse_proxy_service` (437L), `pooled_volume_service` (447L), `replication_protocol` (392L), `object_file_gateway` (370L), `ha_quorum_service` (256L), `enterprise_ops_service` (440L) |
| Lane 3 · P3 Desktop & Hardware (D31–D35) | **#18803** | `e771f5afcdb` | `0c4807fa30af3cf67887a60de2f88049f88dda62` | `app_compat_worker` (453L), `gaming_input_service` (391L), `dock_peripheral_service` (348L), `board_accelerator_matrix` (276L), `workstation_render_service` (337L) |
| Lane 4 · P3 Infra & Virtualization (S31–S37) | **#18805** | `c7caa56bcf0` | `136feed0cde41f5dc8543d7c73d38a7b5e95f54e` | `storage_fabric_service` (473L), `distributed_storage_service` (575L), `native_hypervisor_service` (470L), `vm_migration_service` (397L), `fleet_site_recovery_service` (453L) |

All 22 new OS modules are `<= 592` lines, strictly under `src/os/**` (0 edits to `src/lib/**`), carry `#![allow(primitive_api)]` with rationale where public primitives are exposed, explicit `export`, zero `nil`, zero `gen` params, zero `allow` struct fields, and landed with `Allow-Frozen-Legacy-Update: simple-os`.

## 3. Verification Summary

| Lane | Unit Spec | SPipe System Spec | Generated Manual (`doc/06_spec/`) | Guards |
|---|---|---|---|---|
| Wave A (#18800) | `extension_job_journal_spec.spl`: **5/5 PASS** | LIVE QEMU FAT32: **4/4 boots PASS** | — | ALL PASS |
| Lane 1 · P2 Desktop (#18804) | `p2_desktop_services_spec.spl`: **10/10 PASS** | `simpleos_p2_desktop_spec.spl`: **1/1 PASS** | `simpleos_p2_desktop_spec.md` (**1/1, 0 stubs**) | ALL PASS |
| Lane 2 · P2 Server (#18802) | `p2_server_services_spec.spl`: **6/6 PASS** | `simpleos_p2_server_spec.spl`: **1/1 PASS** | `simpleos_p2_server_spec.md` (**1/1, 0 stubs**) | ALL PASS |
| Lane 3 · P3 Desktop (#18803) | `p3_desktop_hw_spec.spl`: **5/5 PASS** | `simpleos_p3_desktop_hw_spec.spl`: **2/2 PASS** | `simpleos_p3_desktop_hw_spec.md` (**1/1, 0 stubs**) | ALL PASS |
| Lane 4 · P3 Infra (#18805) | `p3_infra_virt_spec.spl`: **11/11 PASS** | `simpleos_p3_infra_virt_spec.spl`: **1/1 PASS** | `simpleos_p3_infra_virt_spec.md` (**1/1, 0 stubs**) | ALL PASS |
| **Totals** | **37/37 unit PASS** | **5/5 SPipe PASS + 4/4 QEMU boots** | **4/4 complete, 0 stubs, 0 `_spec.spl` in `doc/06_spec`** | **ALL PASS** |

Note: Simple specs ran under `bin/local/simple` (seed-interpreter diagnostic on `thor`, MC/DC absent). The ARM64 VirtIO FAT32 persistence check ran live in QEMU 8.2.2 against real compiled `probe.elf` and FAT32 images.

## 4. Honestly Gated / Pending Qualification (`blocked-env` or `pending-host`)

None of the following were claimed as passed on `thor`:
- Physical printers, IPP scanners, USB-C/Thunderbolt docks, tablets, pens, cameras, audio hardware, and physical GPUs/boards (D21, D23, D27, D33, D34)
- Bare-metal hypervisor/vCPU hardware virtualization and physical IOMMU passthrough (S33, S34)
- x86-64 UEFI firmware (`OVMF` not installed on `thor`) and bootable ISO authoring (`xorriso` not installed on `thor`)
- Windows, macOS, and FreeBSD host adapters & external NFS/SMB/S3/OCI interoperability tests
- 24-hour P2 and 72-hour P3 cluster soak runs
- MC/DC coverage report (absent on seed interpreter), `tlc` (TLA+) model checking, and `lean` (Lean 4) proof verification
