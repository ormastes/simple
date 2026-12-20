# SimpleOS P0–P1 Qualification Report (2026-12-20)

- **Target branch:** `release/1.0.0` (`ormastes/simple`)
- **Authoritative plan:** `doc/03_plan/os/simpleos/simpleos_p0_p1_hardware_foundation_desktop_server.md`
- **SPipe feature directory:** `.spipe/simpleos_p0_p1_consumer_server/`
- **Host environment:** `thor` (`aarch64-unknown-linux-gnu`)
- **Toolchain honesty note:** All SSpec specs executed on `bin/local/simple` (Rust bootstrap seed `1.0.0-rc.1`; **seed-interpreter diagnostic, MC/DC absent**). The installed `bin/simple` (`rc-1.0.0-rc.74`) is a Stage-3 bootstrap compiler supporting `compile --format=smf` and `native-build` only (no `test` subcommand). No Stage-4 `aarch64-unknown-linux-gnu` tools RC is published yet on GitHub. Live ARM64 EDK2/AAVMF + Limine + QEMU `-kernel` early-boot verification ran natively via `qemu-system-aarch64` and `aarch64-linux-gnu-gcc`/`ld`.

---

## 1. Merged Delivery Ledger (`release/1.0.0`)

| Wave | Scope | PR | Merge Commit | SSpec Verification (seed-interpreter diagnostic) | Generated Manual (`0 stubs`) |
|------|-------|----|--------------|--------------------------------------------------|------------------------------|
| 1 | SPipe Phase 1–4 + F02 + §5.1 + §7 + F03 | #18696 | `a3cc456b04f` | 11/11 specs (47/47 assertions) PASS | `doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_foundation_drivers_spec.md` (12K) |
| 2 | F04 Boot/Storage + C11 NVFS extensions, walker & quotas | #18702 | `da33e331fff` | 10/10 specs (32/32 assertions) PASS | `doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_p1_storage_nvfs_spec.md` (6.9K) |
| 3 | F05 Identity/Init + F06 Net/Firewall/Trust + C12 Time/Timers + F07 Updates/Backup + F08/S14 Observability | #18707 | `9d3de397214` | 6 new + 2 regression specs (52/52 PASS; `clock_service_spec` 12/16 pre-existing `clock_notify`) | `doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_p1_core_services_spec.md` (7.4K) |
| 4A | §5.2 Pkg↔Launcher + §6.2 Display Scale + D03 Wi-Fi + D11 Clipboard + D12 Hangul/A11y + D13/D14 Power/Audio | #18714 | `df3c9032578` | 7/7 specs (25/25 assertions) PASS | `doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_p1_desktop_services_spec.md` (8.3K) |
| 4B | §6.3 Live GUI/TUI Apps + D01/D02 Integration | #18715 | `8c681fe718d` | 4 new + 4 regression specs (37/37 PASS; `file_manager_spec` 7/49 pre-existing drift) | `doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_p1_desktop_apps_spec.md` (7.0K) |
| 5 | S01 Headless Server + S11 Net Roles + S12 Shared Services + S13 Durable Containers + C13 Fleet Admin | #18717 | `7a03439f014` | 5 new + 3 regression specs (24/24 PASS) | `doc/06_spec/03_system/os/simpleos/feature/simpleos_p0_p1_server_fleet_spec.md` (7.6K) |
| 6 | Q01–Q08 Qualification, Live QEMU Boot, Cross-Wave Audits & Report | (this PR) | pending | Live ARM64 QEMU boot PASS (10/10 markers × 2 paths), formal self-test PASS, all static audits PASS | 6/6 manuals verified (`0` `*.spl` under `doc/06_spec`) |

All `src/lib/**` public API bumps were version-bumped and resealed in `config/build/carbon_lib_packs.sdn` (`simple_common` `2.14.0`, `simple_nogc_sync_mut` `1.48.0`). All `src/os/**` commits carried the `Allow-Frozen-Legacy-Update: simple-os` trailer and passed `push-frozen-migrated-sources`, `push-primitive-api-added`, `push-nil-outside-unsafe-added`, `direct-env-runtime-guard`, and `numbered-artifact-guard`.

---

## 2. Work ID Coverage Matrix

| ID | Deliverable | Key Implementation Files | Evidence Kind | Status |
|----|-------------|--------------------------|---------------|--------|
| F01 | Release engineering & pinned baseline | `doc/03_plan/os/simpleos/simpleos_p0_p1_hardware_foundation_desktop_server.md`, `.spipe/simpleos_p0_p1_consumer_server/` | `qemu-live-boot` + `seed-interpreter-sspec` | Partial (Stage-4 aarch64 tools RC unavailable) |
| F02 | SDK, CID, scoped plugin negotiation, authority, locality | `src/lib/common/plugin/negotiation.spl`, `src/lib/common/app_interface/{authority,runtime}.spl`, `src/os/sosix/host/service_contract.spl`, `src/os/services/storage/block_health_service.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18696) |
| F03 | Instance-aware registry, grant pool, NVMe queue & SMART | `src/os/services/device_registry/registry.spl`, `src/os/services/driver_supervisor/{device_grant_policy,supervisor}.spl`, `src/os/drivers/nvme/{nvme_async,nvme_health}.spl`, `src/lib/nogc_sync_mut/driver/{manifest,registry}.spl` | `seed-interpreter-sspec` + MDSOC audit | Implemented & SSpec PASS (physical NVMe/NIC pending-hardware) |
| F04 | Multi-GPT, backup fallback, mount-by-identity, live installer | `src/lib/nogc_sync_mut/fs_driver/gpt_partition.spl`, `src/os/services/vfs/mount_identity.spl`, `src/os/installer/usb_installer.spl` | `seed-interpreter-sspec` + `qemu-live-boot` | Implemented & SSpec PASS (FAT32 QEMU test blocked on `mcopy`; physical disk pending) |
| F05 | Identity, credentials, DAG init, profiles, safe mode | `src/os/security/identity_service.spl`, `src/os/services/init/init_service.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18707, #18717) |
| F06 | IPv6 dispatch, net profiles, revert timer, firewall, trust roots | `src/os/services/netstack/{net_profile_service,firewall_service,ipv6}.spl`, `src/os/security/trust_root_store.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (physical NIC pending) |
| F07 | Signed A/B updates, rollback, CRC32 full/inc backup & restore | `src/os/services/update/{transactional_rollback,backup_restore_service}.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18707, #18717) |
| F08 | Persistent journal, quota rotation, redaction, metrics, watchdog | `src/os/services/observability/journal_service.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18707) |
| D01 | Live desktop services & GUI/TUI apps (§5.2, §6.2, §6.3) | `src/os/services/pkg/pkg_service.spl`, `src/os/desktop/app_manifest.spl`, `src/os/services/display/display_config_service.spl`, `src/os/apps/{settings,installer_gui,network_monitor,system_monitor,log_viewer,file_manager,disk_manager,package_manager}/` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18714, #18715) |
| D02 | Browser controller Hangul, clipboard & honest timing | `src/os/apps/simple_browser/browser_session_controller.spl` | `seed-interpreter-sspec` | Partial (live graphical QEMU browser & ring-3 ELF target-gated) |
| D03 | Wi-Fi radio state machine & honest absent chipset | `src/os/services/wireless/wifi_manager.spl` | `seed-interpreter-sspec` | Model/replay PASS; live radio `blocked-hardware` |
| S01 | Headless Web+DB separate-identity profile & WAL recovery | `src/os/services/database/simple_db_service.spl`, `src/os/services/server/headless_server_profile.spl` | `seed-interpreter-sspec` + zero-GUI audit | Implemented & SSpec PASS (PR #18717) |
| C11 | All 13 NVFS extensions, 5-phase `nvfs_check`, quotas & resize | `src/os/services/nvfs/driver/extensions.spl`, `src/os/services/nvfs/tool/nvfs_check.spl`, `src/os/services/storage/volume_quota_service.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18702) |
| C12 | SNTP trusted time, calendar timers, missed-run & timezones | `src/os/services/clock_service.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18707) |
| C13 | Unattended fleet enrollment, idempotent apply, Web/TUI admin | `src/os/services/server/fleet_admin_service.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18717) |
| D11 | Per-seat clipboard privacy, drag/drop, notification redaction | `src/os/services/desktop/seat_clipboard_service.spl`, `src/os/desktop/notification_center.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18714, #18715) |
| D12 | Korean 2-Beolsik Hangul IME (`한글 입력 테스트`) & A11y bridge | `src/os/services/input/{hangul_ime,accessibility_service}.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18714) |
| D13 | Power/suspend 50-cycle grant renewal, sensor validity, hibernate gate | `src/os/services/power/power_service.spl` | `seed-interpreter-sspec` | Model/replay PASS; physical battery/suspend `blocked-hardware` |
| D14 | Multi-monitor scaling/hotplug, audio hot-switch, capture consent | `src/os/services/display/display_config_service.spl`, `src/os/services/audio/audio_mixer_service.spl` | `seed-interpreter-sspec` | Model/replay PASS; physical displays/audio/camera `blocked-hardware` |
| D15 | Daily app catalog/projection/association framework | `src/os/services/pkg/pkg_service.spl`, `src/os/desktop/app_manifest.spl` | `seed-interpreter-sspec` | Framework PASS; full office/mail/sync apps deferred to P2–P3 |
| D16 | Multi-renderer qualification (CPU, host GPU, guest Vulkan) | Tracked against issues #18/#19 | `blocked-hardware` | Pending GPU/QEMU display-bench lane |
| S11 | Opt-in DHCP/DNS/NTP/VLAN/bridge/route-revert server roles | `src/os/services/netstack/server_roles.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18717) |
| S12 | SSO, live group/revocation, ACL shares, reverse proxy & cache | `src/os/services/server/shared_services.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18717) |
| S13 | Durable container reconciler v2, limits, 0 orphan mounts | `src/os/services/container/durable_container_reconciler.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18717) |
| S14 | Bounded-label metrics, alerts & single-alert watchdog | `src/os/services/observability/journal_service.spl` | `seed-interpreter-sspec` | Implemented & SSpec PASS (PR #18707) |

---

## 3. Qualification Matrix (Q01–Q08) & Wave 6 Evidence

| Family | Result | Exact Evidence |
|--------|--------|----------------|
| **Q01 · Contracts** | PASS (seed-interpreter) | Scoped plugin negotiation, `OkAbiDeferred` refusal, `AppInterfaceRuntime` locality/dedupe/authority, DRVS ABI v1 mapping (PR #18696) |
| **Q02 · Devices** | PASS (seed-interpreter) | Duplicate-class instance registry, 64-slot grant pool & rollback, NVMe epoch/OOO/cancel/SMART/GUID decode (PR #18696); MDSOC-only audit `0 violations` |
| **Q03 · Interfaces** | PASS (seed-interpreter) | GUI/TUI/service parity for Settings (§6.2), InstallerGUI, NetworkMonitor, SystemMonitor, LogViewer, FileManager, FleetAdmin (PRs #18714, #18715, #18717); One-App OS-conditional audit `0 violations` |
| **Q04 · Recovery** | PASS (seed-interpreter) + live boot PASS | Installer cut recovery, A/B boot-attempt rollback, CRC32 backup/restore with tamper refusal, DB WAL checksum recovery; `check-simpleos-arm64-unified-boot-contract.shs` **PASS** (10/10 markers × 2 boot paths: EDK2/AAVMF + Limine `protocol: linux` + legacy `-kernel`, `EXIT_QEMU_BOOT=0`). The initial FAT32 run lacked `mcopy` (exit 127). The follow-up below passed with staged mtools. |
| **Q05 · Browser & WM** | Partial (`blocked-hardware`) | Controller Hangul IME, seat clipboard, and honest `timing_measured` flag PASS (PR #18715). Live graphical QEMU browser + FPS/p95/soak + ring-3 `.spl` ELF pending target/GPU lane. |
| **Q06 · Server** | PASS (unit/system) + multi-host pending | Separate-identity headless profile, zero GUI/WM imports (`0 violations`), WAL reboot, CRC32 restore, S11/S12/S13/C13 PASS (PR #18717). Two-machine physical network verification pending environment. |
| **Q07 · Formal Checks** | Self-test PASS; provers absent | `sh scripts/check/check-simpleos-boundary-formal-proofs.shs --self-test` **PASS** (`EXIT_FORMAL=0`, rejects stripped theorem). `lean` and `tlc` binaries are not installed on `thor`. |
| **Q08 · Portability** | Linux-arm64 only | Linux `aarch64-unknown-linux-gnu` verified. Windows, macOS, and FreeBSD client runs pending native hosts. |

### Cross-Wave Static & Architecture Audit Summary (Wave 6)
- `find doc/06_spec -name '*_spec.spl' | wc -l`: `0`
- Generated manuals present: `6/6` under `doc/06_spec/03_system/os/simpleos/feature/` (`0 stubs` each)
- MDSOC-only audit (`src/os/drivers/nvme/{nvme_async,nvme_health}.spl`): `0 violations`
- One App, One Host Interface OS-conditional audit (Wave 4B `src/os/apps/**`): `0 violations`
- Headless server zero-GUI audit (`server/`, `simple_db_service.spl`, `server_roles.spl`, `durable_container_reconciler.spl`): `0 violations`
- `pass_todo` audit across Wave 1–5 new sources & SPipe system specs: `0 pass_todo`
- `direct-env-runtime-guard.shs --working`: `PASS`
- `numbered-artifact-guard.shs --working`: `PASS` (`0 numbered artifacts`)

---

### QEMU follow-up on release/1.0.0 through 73d494ed545

**Production qualification remains open.** These runs used the self-hosted LLVM compiler for native Simple objects and Clang for guest runtime fixtures. Each result covers the specific path exercised.

| Path | Evidence | Remaining limit |
|---|---|---|
| ARM64 block I/O | [#18725](https://github.com/ormastes/simple/pull/18725) passed four QEMU boots. The guest wrote an existing FAT32 file’s data sector on slot 30, issued FLUSH, and read it after reboot on slot 31. Read-only media and an injected flush error were handled. A simulated 64-entry queue was rejected. | FAT allocation, full EL0 fsync and sudden power loss remain unverified. |
| RV64 SD boot | [#18701](https://github.com/ormastes/simple/pull/18701) reached native hello through OpenSBI and U-Boot with both a relocated control tree and a supplied board DTB on a 512 MiB guest. | The hello program does not mount a root filesystem. |
| RV64 boot block driver | [#18708](https://github.com/ormastes/simple/pull/18708) compared every byte of the 2,048-sector NVFS partition using the shared C driver on legacy and modern MMIO. Each run reset the device after 17 sectors. | The Simple kernel uses its own block driver. |
| RV64 runtime | [#18728](https://github.com/ormastes/simple/pull/18728) tested Option, signed integers and the negative-index trap. [#18732](https://github.com/ormastes/simple/pull/18732) tested counted strings, array joins, malformed byte arrays and atomic cell reuse. | The storage-only diagnostic linked without the interpreter. It did not mount the root. |

For the FAT32 gate, put Clang, QEMU, mtools and dosfstools on PATH. The host used staged `mcopy` from the cached QEMU toolchain. Run `sh scripts/check/check-simpleos-arm64-virtio-fat32-persistence.shs`. For RV64, use `scripts/check/check-simpleos-rv64-value-abi.shs` and `scripts/check/check-simpleos-rv64-llvm-text.shs`. Pass a 2,048-sector formatter image to `scripts/check/check-simpleos-rv64-nvfs-read.shs` with the OpenSBI and U-Boot paths configured.

The RV64 compiler finished lowering 481 modules before the 30-minute deadline interrupted the build ahead of final linking. A diagnostic entry linked the cached objects with the boot runtime and exercised the Simple storage routines separately. With firmware device discovery it selected the console but found no VirtIO partition. Direct probing of the QEMU MMIO slots found the whole-device image and returned `NVFS DBFS-backed provider open failed: Corrupt`. Input and post-run SHA-256 both equaled `0bad2532b8f6ea23334a3593d277a131df4dce81802bbd39d0f09c56bf67271e`. The error does not establish whether the cause is on-disk content, runtime representation or driver behavior.

## 4. Honest Blocked, Hardware-Gated & Environment-Gated Rows

These items are **NOT** marked PASS and **NOT** converted to `skip()`. Each remains honestly gated with exact prerequisite and resume command:

| Blocked Row | Status | Reason / Missing Prerequisite | Resume Command |
|-------------|--------|------------------------------|----------------|
| Stage-4 self-hosted SSpec & MC/DC evidence | `blocked-toolchain` | No Stage-4 `aarch64-unknown-linux-gnu` tools RC published yet (`bin/simple` is Stage-3 compiler-only) | `sh scripts/release/deploy-gh-rc-local.shs` once aarch64 tools RC publishes, then rerun `bin/simple test` with MC/DC on |
| RV64 NVFS filesystem boot | `blocked-runtime` | The storage-only diagnostic found no VirtIO partition via FDT. A direct whole-device probe reached the DBFS opener and returned `Corrupt`. The full interpreter also has unresolved hosted dependencies. | Diagnose discovery and checkpoint replay separately, then run `sh scripts/check/check-simpleos-riscv64-nvfs-qemu.shs` through persistence and the blank-disk control. |
| Formal theorem prover runs (Q07) | `blocked-toolchain` | `lean` and `tlc` not installed on `thor` | Install Lean/TLC, then `sh scripts/check/check-simpleos-boundary-formal-proofs.shs` |
| Physical x86-64 board, NVMe, NIC, Wi-Fi (D03), battery/thermal/suspend (D13), camera/audio/multi-monitor (D14) | `pending-hardware` | No physical target board/chipset attached on `thor` | Run board bring-up matrix with frozen board model, firmware, and PCI/USB IDs |
| Live QEMU graphical browser, host GPU offload, guest Vulkan, 3-renderer FPS/p95 & 24h soak (D02, D16, Q05) | `blocked-hardware` / `blocked-target` | Requires display/GPU bench & `x86_64-unknown-simpleos` ring-3 `.spl` ELF target | Track under existing issues #18 / #19 and `scripts/check/check-simpleos-arm64-wm-vulkan-pixel-evidence.shs` |
| Multi-machine remote server verification (Q06) | `pending-env` | Requires two separate machines over physical network | Execute remote login, deploy, query, restart, restore, and revoke from external client host |
| Cross-OS client qualification: Windows, macOS, FreeBSD (Q08) | `pending-env` | Only `linux-aarch64` host available in this session | Run client SSpec & PTY suite on Windows, macOS, and FreeBSD hosts |
| Pre-existing unrelated test drift: `clock_service_spec.spl` | `known-preexisting` | 12/16 PASS; 4 failures from `unknown extern function: clock_notify` in interpreter mode (existing `ClockService` untouched) | Resolve interpreter extern binding for `clock_notify` in dedicated fix PR |
| Pre-existing unrelated test drift: `file_manager_spec.spl` | `known-preexisting` | 7/49 PASS; expects `SortField`, `format_kind`, `kind_icon`, `_resolve_open_path`, `_should_navigate_in_place` (0 occurrences on `origin/release/1.0.0`) | Reconcile legacy `file_manager_spec.spl` expectations in dedicated PR |

---

## 5. Handoff to P2–P3 (`simpleos_p2_p3_advanced_desktop_server.md`)

- **Driver & accelerator packages:** F02–F03 conformance contracts, capacity pool, hotplug generation safety, NVMe queue/SMART parser, and `os.block.health` reference service are merged on `release/1.0.0`.
- **Professional desktop:** §5.2 package↔launcher projection, §6.2 display scaling workflow, §6.3 live app wiring, D11 per-seat privacy/clipboard, D12 Korean 2-Beolsik Hangul IME & A11y bridge, D13/D14 power/audio/capture-consent services are merged.
- **Enterprise storage:** F04 multi-GPT/mount-by-identity/installer revalidation, F07 CRC32 backup/restore, and C11 all 13 NVFS extensions + 5-phase `nvfs_check` + quotas are merged.
- **Cluster & VM roles:** S01 headless Web+DB profile (zero GUI imports, WAL checksum, CRC32 restore), S11 opt-in net roles, S12 SSO/ACL/proxy, S13 durable container reconciler v2 (0 orphan mounts), and C13 idempotent fleet admin are merged.

### RV64 borrowed string length follow-up

The saved device-tree trace passes a borrowed pointer for `virtio,mmio` to
`rt_string_char_count`. The DBFS snapshot decoder also checks the length of
borrowed lines. The RV64 LLVM text fixture reproduced the failed 11-character
assertion before the fix and emitted `RV64_LLVM_TEXT_OK` in QEMU after it.
Coverage includes tagged, literal and borrowed text, UTF-8 with an embedded
NUL, empty text and nil. The fixture parks after its verdict.

Offline inspection found matching DBFS replicas and valid checkpoint and
payload checksums in the diagnostic image. Guest partition discovery and
NVFS mount remain unverified after this change.

### RV64 persistent TCP stream

Run `sh scripts/check/check-simpleos-rv64-tcp.shs --sustained-only` for the
64-line stream case. The original modern MMIO guest timed out at 3,162 of
11,904 echo bytes. With receive-window accounting, modern and legacy MMIO
each returned all 11,904 bytes in order over one connection. Both also passed
with the host closing its write side immediately after sending. The checker
requires byte equality, EOF and a guest completion marker.

The RV64 boot runtime reserves one ring slot, acknowledges contiguous bytes
only and keeps buffered input available after peer FIN. Transmit queue retries
are bounded. Callers of `rt_net_send_bytes` must handle a short count or a
negative error. This test covers a burst through QEMU user networking.
Long-duration, packet-loss recovery and throughput qualification remain open.

The admission case (`--admission-only`) checks source-port reuse by distinct
IP addresses and full-queue rejection inside the guest. It also opens two
simultaneous host connections and checks replies in reverse order. Both
MMIO transports passed. The two host connections use separate source ports.

### QEMU receive loss, queue wrap and display evidence

Use `sh scripts/check/check-simpleos-rv64-tcp.shs` with one option per run.

- `--loss-only` retires one guest RX descriptor before TCP sees it. The host
  sends a single randomized line once. Both MMIO versions recovered in
  1.501 s, with a byte match against the retained buffer and host input,
  exact echo and EOF. This exercises QEMU user networking retransmission
  toward the guest. Guest transmit retransmission remains unqualified.
- `--soak-only` checks 65,536 echo records across 17 connections. One TX
  descriptor per echo guarantees a 16-bit index wrap. Each mode transferred
  11,862,016 bytes in each direction with ordered byte comparison and EOF.
  Modern took 2.708 s and legacy 3.014 s. These short local durations include
  payload creation. They do not establish a sustained performance target.
- `--soak-modern` selects the modern transport for diagnosis. An earlier
  16,384-record experiment stopped on a guest echo failure at 30,589 bytes
  on the first modern connection. The instrumented experiment and larger
  wrap test passed. The intermittent failure remains open. The fixture
  distinguishes receive, TX queue saturation and other send failures.

The ARM64 scanout check in `scripts/check/check-simpleos-arm64-gpu-scanout.shs`
compared two 320×200 QMP screenshots against expected pixels including the
unchanged region outside a partial update. This exercises the framebuffer
ABI with a fixture-owned VirtIO queue. Hardware acceleration remains open.

A separate RV64 guest linked LLVM output from the self-hosted compiler for
GPU clipping and network receive bounds at `da42ede0f75`. The guest printed
`RV64_COMPILED_BOUNDARIES_OK` and exited successfully. This was a targeted
helper probe with a C harness. Full kernel compilation remains unqualified.

### RV64 guest transmit recovery and ARM64 GPU runtime

The RV64 QEMU boot socket now retains up to 8 KiB of unacknowledged
payload per socket. `rt_net_send_bytes` reports locally accepted bytes or
a negative error. A short positive count leaves the remaining suffix with
the caller. The sender stages at most 1,200 bytes on the stack and honors
the peer window. Polling drives retries using the QEMU virt 10 MHz timer.
The local queue wait is bounded at 20 ms per submission.

`rt_net_close` drains pending data before FIN and waits for its ACK. It
releases the descriptor even when it reports failure. With no ACK progress,
the initial transmission and two retries use 1, 2 and 4 second waits.
Each wait also has an absolute 8 second cap even during slow ACK progress.
Timeout returns -110. Queue pressure beyond 20 ms can return -11. This boot
transport still depends on callers polling. It has no background timer,
adaptive congestion control or general WAN qualification.

Both modern and legacy MMIO passed these distinct QEMU checks via
`sh scripts/check/check-simpleos-rv64-tcp.shs` with one option per run.

- `--tx-loss-only` simulated loss after local acceptance of the first data
  segment, all data attempts, and the first FIN on successive connections.
  It checked the retry sequence and payload, exact echo, timeout, descriptor
  reuse and EOF.
- `--tx-window-only` injected 5 ms of queue pressure with initial guest
  peer-window state set to 17 and zero bytes. Each 17,000-byte send crossed
  the 32-bit sequence boundary and wrapped the retained data buffer.
  The host verified every byte through EOF.

The earlier intermittent 169-record failure remains unattributed. A separate
full-queue experiment reproduced a local refusal after roughly 1 ms with the
previous implementation. The new automatic retry covered that failure mode.

ARM64 PR #18808 moved the MMIO 2D queue into the boot runtime. The guest
passed 256,000 pixel comparisons across four frames and returned -19 with
no GPU. The test calls the C API directly. Compiled Simple application
linkage and host hardware acceleration remain unverified.
