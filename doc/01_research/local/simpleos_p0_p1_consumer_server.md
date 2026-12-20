# Local Research: SimpleOS P0–P1 Foundation, Consumer Desktop & Server

Source review on `release/1.0.0` (`5516e449506`, host `thor` `aarch64-unknown-linux-gnu`) against `doc/03_plan/os/simpleos/simpleos_p0_p1_hardware_foundation_desktop_server.md`.

<!-- sdn-diagram:id=simpleos-intake -->
```sdn
diagram:
  id: simpleos-intake
  kind: component
  title: SimpleOS P0-P1 Current State Intake
  nodes:
    - { id: sdk, label: "SDK Contracts & Plugin (partial)", group: sdk }
    - { id: devreg, label: "DeviceRegistry (replaces same-class, leaks slots)", group: platform }
    - { id: sup, label: "Supervisor & GrantBroker (4 slots, unreconciled)", group: platform }
    - { id: nvme, label: "NVMe Async (by-value queue) & Health (missing)", group: drivers }
    - { id: nvfs, label: "NVFS Ext (13/19 unsupported) & Check (stub)", group: storage }
    - { id: apps, label: "Desktop Apps (mostly mockup/local model)", group: desktop }
    - { id: srv, label: "Init/Net/Update/Container/Obs (partial/model)", group: server }
  edges:
    - { from: apps, to: sdk, label: "missing CID & live readback" }
    - { from: sup, to: devreg, label: "unwired" }
    - { from: nvme, to: sdk, label: "missing SOSIX op/epoch" }
    - { from: srv, to: sdk, label: "missing locality & identity" }
```

## Intake Classification Matrix

| Work ID | Key Existing Files | Current Status | Primary Gaps |
|---|---|---|---|
| F02 / §5.1 / §7 | `src/lib/common/plugin/negotiation.spl`, `src/lib/common/app_interface/{authority,runtime}.spl`, `src/os/sosix/host/service_contract.spl` | partial | Flat `accepted_digests`, `OkAbiDeferred` not blocked from native exec, unbounded `dedupe_log`, `authority_parse_regions_sdn` misses resource/op rules, no `ExecutionLocality`/`SosixOperationLocality` |
| F03 | `src/os/services/device_registry/registry.spl`, `src/os/services/driver_supervisor/{device_grant_policy,grant_broker,supervisor}.spl`, `src/lib/nogc_sync_mut/driver/{manifest,registry}.spl`, `src/os/drivers/nvme/nvme_async.spl` | partial | Registry overwrites same-class & leaks slots; no `DeviceRef`/`watch`/paging; grant brokers hardcoded 4 slots & unwired from supervisor; no explicit `DriverClass`->`CLASS_*` map; `nvme_async` stores queue by value; no SMART/EUI64/NGUID decoder |
| F04 / C11 | `src/lib/nogc_sync_mut/fs_driver/gpt_partition.spl`, `src/os/installer/usb_installer.spl`, `src/os/services/nvfs/{driver/extensions,tool/nvfs_check}.spl` | partial / stub | Single-partition GPT only; `usb_installer` writes `/tmp/partition_plan.sdn`; 13/19 NVFS extension methods return `Unsupported`; all 5 `nvfs_check` phases stubbed |
| F05 | `src/os/services/init/{init_service,service_dependency_policy,service_manager_main}.spl`, `src/os/security/` | partial | No OS user/group/session DB; no persistent init enablement; silent cycle handling; no safe-mode/server profile |
| F06 / S11 / C12 | `src/os/services/netstack/`, `src/os/services/clock_service.spl`, `src/os/apps/sshd/ssh_sftp_v3.spl` | partial | IPv6 codecs unwired in live `NetstackService`; no DHCP daemon/DNS resolver/persistent routes/firewall/trust roots/SNTP/calendar timers |
| F07 | `src/os/services/update/{transactional_rollback,tuf_versioned_v2}.spl` | partial / model | Strong TUF/SLSA verification; `TransactionalUpdateManager` is an 81-LOC in-memory model; no backup/restore |
| F08 / S14 | `src/os/kernel/log/`, `src/os/tools/log/journal.spl`, `src/os/apps/log_viewer/` | partial / mockup | Volatile ring buffer only; no persistent journal/quota/rotation/audit/crash export/metrics |
| §5.2 / §6 / D01–D16 | `src/os/services/{pkg,launcher,display}/`, `src/os/apps/{settings,installer_gui,disk_manager,network_monitor,system_monitor,package_manager,file_manager,screen_locker,simple_browser}/`, `src/lib/common/ui/clipboard_service.spl` | partial / mockup | `pkg_service` IPC loop uses `"pending"` and has zero callers; `app_manifest` defaults-only; Settings/Installer/Disk/Net/SysMon/PkgMgr mockups; no IME/Hangul/Wi-Fi/Bluetooth/desktop audio mixer/OS power service |
| S01 / S13 / C13 | `src/os/apps/servers_user/`, `src/os/apps/dbd/`, `src/os/services/container/` | partial | Combined HTTP+DB process; `dbd` marks TLS/tx/dbfs durability blocked; `SimpleOsContainerProviderV1` is single-attempt with no recovery/logs; no fleet admin |

## Environment & Tooling Constraints
- Host `thor` is `aarch64-unknown-linux-gnu`. `bin/local/simple` is the Rust bootstrap seed (`1.0.0-rc.1`), so interpreter SSpec receipts must be labeled seed-interpreter diagnostic (`MC/DC absent`).
- QEMU binaries are available under `/home/yoon/.local/simpleos-tools/bin/qemu-system-*`.
- Physical x86-64/ARM64/RV64 boards, Wi-Fi/Bluetooth hardware, and Windows/macOS/FreeBSD hosts are unavailable on `thor`; those rows stay explicitly tracked as pending-hardware/other-OS.
- Main worktree `/home/yoon/dev/simple` has active concurrent work (`work/rel100-nvfs-device-abi`); all Wave 1 work uses isolated worktree `/home/yoon/dev/simple-wt-simpleos-p0p1`.

## Risks
- Changing public APIs in `src/lib/common` or `src/lib/nogc_sync_mut` triggers `carbon_lib_packs.sdn` version bump and CRC32 reseal requirements.
- Existing tests (`device_grant_policy_spec.spl`, `negotiation_spec.spl`, `driver_manifest_test.spl`) pin backwards-compatible behavior (`ManagedDeviceGrantBroker.create()` 4-slot default, `negotiate()` unchanged, `DRVS_ABI_REV = 1`).
- `src/os/drivers/**` and `src/os/kernel/**` must remain strictly MDSOC-only (no ECS, UI, or SDN parsing).
