# Feature Requirements: SimpleOS P0–P1 Consumer Desktop & Server

Plan reference: `doc/03_plan/os/simpleos/simpleos_p0_p1_hardware_foundation_desktop_server.md`.

| ID | Plan Ref | Requirement | Wave |
|---|---|---|---|
| REQ-SOS-001 | F01 | Pin source, compiler stage, SDK, firmware, and hardware matrix; distinguish seed vs self-hosted receipts. | W1 / W6 |
| REQ-SOS-002 | F02 / §5.1 | Scoped per-interface plugin digest pinning; `OkAbiDeferred` is planning-only and denied native execution. | W1 |
| REQ-SOS-003 | F02 / §6.1 | `AppInterfaceRuntime` enforces bounded `dedupe_log` FIFO eviction and `authority_parse_policy_sdn` parses rules/ceilings. | W1 |
| REQ-SOS-004 | §7 | Explicit `Local` / `Remote` / `ReadOnly` / `Unsupported(reason)` locality banner and refusal of silent remote-to-local fallback in SDK and SOSIX host contracts. | W1 |
| REQ-SOS-005 | §5.1 / F02 | Reference `os.block.health` (`storage.health.read`) service supports concurrent disks, fixture/hosted/live-NVMe/absent providers, generation-bound handles, upgrade admission, and rollback isolation. | W1 |
| REQ-SOS-006 | F03 | Instance-aware `device_registry` keys by `(class_id, instance_id)` with `boot_id`/`attachment_generation`, slot reuse, default selection, paged listing, and bounded watch/resync ring. | W1 |
| REQ-SOS-007 | F03 | Reconciled `ManagedDeviceGrantBroker` supports profile-sized capacity pools (64-slot default profile, 4-slot `create()` compatibility) with atomic slot reservation/rollback wired into `supervisor.spl`. | W1 |
| REQ-SOS-008 | F03 | SDK `DriverClass` maps explicitly to OS `CLASS_*` IDs (no ordinal casts) with DRVS ABI rev 1 preserved; `DriverRegistry` exposes `suspend_at`/`resume_at`/`ioctl_at`/`unregister_at`. | W1 |
| REQ-SOS-009 | F03 | Queue-owned `NvmeCompletionDispatcher` tracks `(queue_id, queue_epoch, cmd_id, op_id)` with stale/cancel/OOO handling; `nvme_health` parses 512-byte SMART/Health logs and Identify Namespace EUI64/NGUID durable IDs. | W1 |
| REQ-SOS-010 | F04 | Multi-partition GPT + backup header fallback, VFS mount-by-identity, live `usb_installer` with replug generation revalidation and durable cut-point log. | W2 |
| REQ-SOS-011 | C11 | Wire all 13 `nvfs/driver/extensions.spl` methods, implement all 5 `nvfs_check.spl` offline walker phases, partition resize preview + volume/quota service. | W2 |
| REQ-SOS-012 | F05 | Local OS user/group/session/principal lifecycle, credential refs, DAG cycle-detecting persistent `init_service`, readiness, restart limits, quarantine, and safe-mode/server profiles. | W3 |
| REQ-SOS-013 | F06 / S11 | Live IPv6 dispatch in netstack, DHCP/DNS/route persistence + revert timer, firewall profiles, managed trust roots, opt-in DNS/DHCP/NTP/VLAN/bridge roles. | W3 / W5 |
| REQ-SOS-014 | F06 / C12 | SNTP/wall-clock trusted time, calendar/monotonic timers, missed-run policy, timezones, cert renewal, secret store, health alerts. | W3 |
| REQ-SOS-015 | F07 | Durable A/B OS update state, boot-attempt counter, health commit gate, TUF/SLSA verification, backup and clean-disk restore. | W3 |
| REQ-SOS-016 | F08 / S14 | Persistent journal with bounded quota/rotation, audit log, redacted crash export, Spy hook, metrics/alerts/watchdog. | W3 / W5 |
| REQ-SOS-017 | §5.2 | Wire `pkg_service` IPC to `launcher_catalog_projection` & `launcher_association_registry` with resumable transactions and conflict resolution; load active catalog in `app_manifest`. | W4 |
| REQ-SOS-018 | §6.2 / §6.3 | End-to-end DisplayService scale preview/commit/revert + CID; replace static/mockup apps (Settings, InstallerGUI, DiskManager, NetworkMonitor, SystemMonitor, PackageManager, FileManager, LogViewer) with live owner-backed actions. | W4 |
| REQ-SOS-019 | D01 / D11 | Integrate ScreenLocker/PowerMenu/per-seat clipboard/notifications/drag-drop/search/session restore into DesktopShell with privacy boundaries. | W4 |
| REQ-SOS-020 | D02 / D12–D16 | BrowserSessionController live wiring, Korean Hangul 2-beolsik IME (`한글 입력 테스트`), accessibility bridge, Wi-Fi/Bluetooth/audio-mixer/power services, multi-monitor, renderer qualification. | W4 |
| REQ-SOS-021 | S01 | Separate-identity headless Web+DB server profile with zero WM/GUI imports and durable flush/kill/reboot/restore. | W5 |
| REQ-SOS-022 | S12 / S13 | Directory/SSO/file-share/proxy services; durable OCI container reconciliation, resource limits, persistent mounts, virtual networking. | W5 |
| REQ-SOS-023 | C13 | Declarative unattended install, enrollment, target inventory, idempotent web/TUI fleet administration. | W5 |
| REQ-SOS-024 | Q01–Q08 | SSpec tests, `spipe-docgen` manuals (`0 stubs`), mandatory audits, QEMU regression receipts, honest blocked/pending-hardware tracking. | W1–W6 |
