# SPipe State: simpleos_p0_p1_consumer_server

## Task Type
feature

## Refined Goal
Complete SimpleOS P0–P1 hardware foundation, professional consumer desktop, and headless server requirements on `release/1.0.0` per `doc/03_plan/os/simpleos/simpleos_p0_p1_hardware_foundation_desktop_server.md` with verified SSpec specs, generated manuals, and honest host/hardware evidence tracking.

## Acceptance Criteria
- **AC-1:** (F02, §5.1, §7) SDK plugin negotiation supports scoped per-interface digest pins and blocks `OkAbiDeferred` from native execution; `AppInterfaceRuntime` bounds `dedupe_log` and enforces `ExecutionLocality`/`HostTargetBanner` without silent remote-to-local fallback; `authority_parse_policy_sdn` parses policy/regions/resource_rules/operation_rules; SOSIX host contract advertises `SosixOperationLocality`; `os.block.health` reference service handles fixture/hosted/live-NVMe/absent providers and generation-safe upgrade/rollback.
- **AC-2:** (F03) `device_registry` indexes by `(class_id, instance_id)` with `boot_id`/`attachment_generation`, reuses inactive slots, supports paged listing, default selection, and bounded `watch`/resync; `ManagedDeviceGrantBroker` supports profile-sized capacity pools (64-slot default profile, 4-slot backwards-compat `create()`) with atomic slot reservation/rollback reconciled into `supervisor.spl`; SDK `manifest.spl` maps `DriverClass` explicitly to OS `CLASS_*` IDs (no ordinal casts) and `registry.spl` exposes suspend/resume/ioctl/unregister; `nvme_async` owns queue epoch/command dispatch with stale/cancel/OOO handling and `nvme_health` parses 512-byte SMART/Health log and Identify Namespace EUI64/NGUID durable IDs.
- **AC-3:** (F04, C11) Multi-partition GPT + backup header fallback, VFS mount-by-identity, live `usb_installer` with replug generation revalidation & durable cut-point log, all 13 `nvfs/driver/extensions.spl` methods wired, all 5 `nvfs_check.spl` offline walker phases implemented, partition resize preview + volume/quota service.
- **AC-4:** (F05–F08, C12, S14) OS identity/users/groups/sessions/credential refs, DAG cycle-detecting persistent `init_service` + profiles/safe mode, IPv6 live dispatch in netstack, DHCP/DNS/route persistence + revert timer, firewall, trust roots, SNTP/wall-clock/calendar timers/timezones, durable A/B updates + boot-attempt counter + TUF/SLSA + backup/restore, persistent journal/quota/rotation/audit/crash export/metrics/watchdog.
- **AC-5:** (§5.2, §6, D01–D03, D11–D16) `pkg_service` IPC + launcher projection/conflict resolution, `app_manifest` active catalog, DisplayService scale preview/commit/revert + multi-monitor, live GUI/TUI apps (Settings, InstallerGUI, DiskManager, NetworkMonitor, SystemMonitor, PackageManager, FileManager, LogViewer), ScreenLocker+Shell seat integration, per-seat clipboard, Korean Hangul IME (`한글 입력 테스트`), accessibility/wireless/audio-mixer/power services, BrowserSessionController live wiring.
- **AC-6:** (S01, S11–S13, C13) Separate-identity headless Web+DB profile with zero WM/GUI imports & durable flush/kill/reboot/restore, opt-in S11 DNS/DHCP/NTP/VLAN/bridge roles, S12 directory/SSO/file-share/proxy, S13 durable container reconciliation + resource enforcement + mounts, C13 declarative fleet/unattended install + web/TUI admin.
- **AC-7:** (Q01–Q08) SPipe specs pass with real assertions, generated manuals under `doc/06_spec/` report `0 stubs`, mandatory guards pass, live QEMU regressions recorded where available on `thor`, and unavailable physical boards / other OSes are honestly tracked as blocked/pending-hardware.

## Manual Shape
| Scenario Group | Visibility | Capture Kind | Helper / Notes |
|---|---|---|---|
| Scoped plugin admission & native execution gate | show | api | `setup_block_health_host_offer` |
| Multi-instance device registry & watch/resync | show | api | `register_two_block_devices` |
| Managed grant pool reservation & rollback | show | api | `setup_managed_grant_broker` |
| NVMe queue-owned completion & SMART/GUID decode | show | binary | `build_smart_health_log_fixture` |
| `os.block.health` upgrade, rollback & stale-handle rejection | show | api | `setup_block_health_service` |
| Edge: `OkAbiDeferred`, stale epoch, full pool, silent fallback refusal | folded | api | negative controls |

## Cooperative Review
- **Sidecars:** N/A (Waves 1–6 executed sequentially with direct high-capability planning + execution review checkpoints).
- **Merge owner:** Wave branch PR owner (`work/rel100-simpleos-w1-foundation-drivers`).
- **Final reviewer:** Planning model checkpoint between every wave.

## Wave Checklist
- [x] Wave 1: SPipe Phase 1–4 + F02 + §5.1 + §7 + F03 + SSpec + docgen + PR #18696 (merged `a3cc456b04f`)
- [x] Wave 2: F04 + C11 + PR #18702 (merged `da33e331fff`)
- [x] Wave 3: F05 + F06 + F07 + F08/C12/S14 + PR #18707 (merged `f2a0503f0a9`)
- [x] Wave 4A: §5.2 + §6.2 + D03 + D11–D14 consumer desktop services + PR #18714 (merged `df3c9032578`)
- [x] Wave 4B: §6.3 live GUI/TUI apps + D01/D02 integration + PR #18715 (merged `8c681fe718d`)
- [x] Wave 5: S01 + S11–S14 + C13 + PR #18717 (merged `7a03439f014`)
- [x] Wave 6: Q01–Q08 qualification + live ARM64 QEMU boot PASS + formal self-test PASS + cross-wave audits PASS + report (`doc/09_report/os/simpleos_p0_p1_qualification_report_2026-12-20.md`)

## Wave 6 Qualification & Audit Receipts
- `check-simpleos-arm64-unified-boot-contract.shs`: **PASS** (`EXIT_QEMU_BOOT=0` — 10 markers × 2 boot paths: EDK2/AAVMF pflash + Limine `protocol: linux` self-relocation and legacy `-kernel`)
- `check-simpleos-boundary-formal-proofs.shs --self-test`: **PASS** (`EXIT_FORMAL=0` — rejects stripped theorem)
- `check-simpleos-arm64-virtio-fat32-persistence.shs`: **blocked-env** (`EXIT_VIRTIO_FAT32=127` — `mcopy` / `mtools` not installed on `thor`)
- Cross-wave static audits: `doc/06_spec` `*.spl` = `0`, `6/6` generated manuals complete (`0 stubs`), MDSOC-only (`nvme`) = `0 violations`, One-App OS conditionals (Wave 4B apps) = `0 violations`, Headless server zero-GUI = `0 violations`, `pass_todo` = `0`, `direct-env-runtime-guard --working` = `PASS`, `numbered-artifact-guard --working` = `PASS`
- Qualification report: `doc/09_report/os/simpleos_p0_p1_qualification_report_2026-12-20.md` (lists all honestly gated hardware, toolchain, and other-OS rows with resume commands)

## Wave 5 Verification Receipts (seed-interpreter diagnostic on thor aarch64-unknown-linux-gnu)
- `headless_server_s01_spec.spl`: 2/2 PASS
- `net_roles_shared_services_spec.spl`: 2/2 PASS
- `durable_container_reconciler_spec.spl`: 2/2 PASS
- `fleet_admin_c13_spec.spl`: 1/1 PASS
- `simpleos_p0_p1_server_fleet_spec.spl`: 2/2 PASS
- Regressions: `simple_db_service_spec.spl` (4/4), `runtime_provider_v1_spec.spl` (3/3), `container_manager_spec.spl` (8/8)
- Headless GUI-import audit: `0` matches across `server/`, `simple_db_service.spl`, `server_roles.spl`, `durable_container_reconciler.spl`
- `spipe-docgen`: `Complete documentation: 1/1 (100%), Stubs: 0/1 (0%)` (`doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_p1_server_fleet_spec.md`)
- Note: executed on `bin/local/simple` (Rust bootstrap seed; MC/DC absent). Multi-host remote server testing (`Q06`) across two physical machines remains environment-gated.

## Wave 4B Verification Receipts (seed-interpreter diagnostic on thor aarch64-unknown-linux-gnu)
- `settings_installer_netmon_live_spec.spl`: 3/3 PASS
- `sysmon_logviewer_filemanager_live_spec.spl`: 4/4 PASS
- `disk_pkg_bridge_privacy_browser_spec.spl`: 4/4 PASS
- `simpleos_p0_p1_desktop_apps_spec.spl`: 2/2 PASS
- Regressions: `disk_manager_app_spec.spl` (4/4), `package_manager_gui_spec.spl` (7/7), `notification_center_spec.spl` (5/5), `wm_tools_and_opt_spec.spl` (8/8)
- Known pre-existing drift (untouched): `file_manager_spec.spl` (7/49 — expects `SortField`, `format_kind`, `kind_icon`, `_resolve_open_path`, `_should_navigate_in_place`, which had 0 occurrences in `origin/release/1.0.0:src/os/apps/file_manager/file_manager.spl`)
- `spipe-docgen`: `Complete documentation: 1/1 (100%), Stubs: 0/1 (0%)` (`doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_p1_desktop_apps_spec.md`)
- Note: executed on `bin/local/simple` (Rust bootstrap seed; MC/DC absent; Stage-4 `aarch64-unknown-linux-gnu` tools RC unavailable). Live QEMU graphical browser & ring-3 `.spl` ELF remain hardware/target-gated.

## Wave 4A Verification Receipts (seed-interpreter diagnostic on thor aarch64-unknown-linux-gnu)
- `pkg_launcher_projection_spec.spl`: 5/5 PASS
- `display_config_scale_spec.spl`: 3/3 PASS
- `seat_clipboard_privacy_spec.spl`: 3/3 PASS
- `hangul_ime_accessibility_spec.spl`: 4/4 PASS
- `wifi_power_audio_services_spec.spl`: 4/4 PASS
- `simpleos_p0_p1_desktop_services_spec.spl`: 3/3 PASS
- Regression: `bf9_sci_launcher_policy_projection_spec.spl`: 3/3 PASS
- `spipe-docgen`: `Complete documentation: 1/1 (100%), Stubs: 0/1 (0%)` (`doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_p1_desktop_services_spec.md`)
- Audits: `direct-env-runtime-guard.shs --working` PASS, `numbered-artifact-guard.shs --working` PASS, `0 pass_todo`, all 9 source files `<= 800` lines, `find doc/06_spec -name '*_spec.spl' | wc -l == 0`
- Note: executed on `bin/local/simple` (Rust bootstrap seed; MC/DC absent; Stage-4 `aarch64-unknown-linux-gnu` tools RC unavailable). Physical Wi-Fi chipset, physical battery/thermal sensors, and physical suspend/resume remain hardware-gated.

## Wave 3 Verification Receipts (seed-interpreter diagnostic on thor aarch64-unknown-linux-gnu)
- `identity_and_trust_spec.spl`: 2/2 PASS
- `init_dag_profiles_spec.spl`: 2/2 PASS
- `net_profile_firewall_spec.spl`: 3/3 PASS
- `update_backup_restore_spec.spl`: 2/2 PASS
- `journal_observability_spec.spl`: 2/2 PASS
- `simpleos_p0_p1_core_services_spec.spl`: 3/3 PASS
- Regressions: `init_service_spec.spl` (33/33 PASS), `tuf_versioned_v2_spec.spl` (5/5 PASS), `clock_service_spec.spl` (12/16 — 4 pre-existing `unknown extern function: clock_notify` in interpreter mode; existing `ClockService` lines untouched)

## Wave 2 Verification Receipts (seed-interpreter diagnostic on thor aarch64-unknown-linux-gnu)
- `mount_identity_spec.spl`: 2/2 PASS
- `usb_installer_durability_spec.spl`: 3/3 PASS
- `nvfs_extensions_wired_spec.spl`: 2/2 PASS
- `nvfs_check_walker_spec.spl`: 3/3 PASS
- `volume_quota_service_spec.spl`: 2/2 PASS
- `simpleos_p0_p1_storage_nvfs_spec.spl`: 2/2 PASS
- Regressions: `gpt_partition_spec.spl` (8/8), `nvfs_check_test.spl` (3/3), `extension_test.spl` (5/5), `usb_installer_layout_spec.spl` (2/2)
- `spipe-docgen`: `Complete documentation: 1/1 (100%), Stubs: 0/1 (0%)` (`doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_p1_storage_nvfs_spec.md`)

## Phase Checklist
- [x] 1-dev
- [x] 2-research
- [x] 3-arch
- [x] 4-spec
- [x] 5-implement (Waves 1–5 merged: PRs #18696, #18702, #18707, #18714, #18715, #18717)
- [x] 6-refactor (Cross-wave MDSOC-only, One-App, headless zero-GUI, `<= 800` lines, `0 nil`, `0 pass_todo`, 6/6 manuals aligned)
- [x] 7-verify (Wave 6: live ARM64 QEMU boot PASS, formal self-test PASS, all static/repo audits PASS; hardware/other-OS/Stage-4 rows honestly gated in report)
- [x] 8-ship (Waves 1–5 merged to `release/1.0.0`; Wave 6 qualification report PR landing)

## Wave 1 Verification Receipts (seed-interpreter diagnostic on thor aarch64-unknown-linux-gnu)
- `bin/local/simple` (Rust bootstrap seed `1.0.0-rc.1`; MC/DC absent, self-hosted Stage-4 aarch64 tools RC unavailable)
- `device_registry_spec.spl`: 5/5 PASS
- `supervisor_grant_pool_spec.spl`: 4/4 PASS
- `nvme_async_health_spec.spl`: 4/4 PASS
- `block_health_service_spec.spl`: 2/2 PASS
- `simpleos_p0_foundation_drivers_spec.spl`: 4/4 PASS
- Regression specs: `negotiation_spec.spl` (6/6), `app_interface_authority_query_spec.spl` (4/4), `host_service_contract_spec.spl` (6/6), `driver_manifest_test.spl` (7/7), `driver_registry_writeback_spec.spl` (2/2), `device_grant_policy_spec.spl` (3/3)
- `spipe-docgen`: `Complete documentation: 1/1 (100%), Stubs: 0/1 (0%)` (`doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_foundation_drivers_spec.md`)
- `build-carbon-libs.shs --check-versions`: PASS (`simple_common` 2.14.0, `simple_nogc_sync_mut` 1.47.0, resealed `xxh3_958515da5aee424f`)
- `direct-env-runtime-guard.shs --working`: PASS
- `numbered-artifact-guard.shs --working`: PASS (0 numbered artifacts)
- `find doc/06_spec -name '*_spec.spl' | wc -l`: `0`
