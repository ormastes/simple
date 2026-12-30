# Plan 3 — Simple Orchestrator: Network Boot, Host OS Provisioning and SSD Boot/Cache Fleet

**Date** · 2026-12-27 (KST) · **Target** · existing Simple Orchestrator + SimpleOS, hosted OS provisioning, SSD-backed network storage.  
**Related plans** · [Plan 1 — Universal installer](simple_universal_installer_plan.md) · [Plan 2 — SPM cooperation and stores](simple_spm_installer_marketplace_cooperation_plan.md).  
**Goal** · From an authorized bare or existing host, select a named host profile and OS, boot over network or install to designated disk, enroll the installed host, and deploy Simple apps/libs/daemons through SPM and the universal installer. Support SSD-backed shared boot images with per-PC writable state, and PCs with a local SSD used as a safe cache or a permanent installed disk. Preserve a hardware-oriented exokernel design on SimpleOS and operate the provisioning control plane on existing Linux/Windows/BSD/macOS hosts where qualified.

## Implementation guide

Use a Linux provisioning server and isolated x86-64 UEFI guests for the first experiment. Client A boots without any local disk. Client B uses its SSD only for disposable verified image chunks. Client C receives a permanent OS on an explicitly approved disk. All three require independent receipts. No physical host layout or storage medium has been selected.

| Decision | Detailed section |
|---|---|
| Pick a mode and configure a machine | §§2–7 describe ownership and setup. §§7.1–7.3 give profiles, boot-service deployment and the first lab sequence. |
| Keep apps and OS images current | §7.4 covers after-start checks, next-session prompts and controlled fleet rollouts. |
| Locate existing code and gaps | §§1 and 11 identify provider and source boundaries. Prefer the detailed pinned findings in §11 when reconciling an older plan. |
| Implement the boot chain and root filesystem | §§12–14 specify protocol routing, authenticated jobs, image construction, cache and exclusive writable storage. |
| Install Linux, Windows, BSD or SimpleOS | §15 details target-specific adapters. §§16–17 define tests, performance calculations, failure handling and promotion. |

## 1. Existing plans and implementation evidence

Inspected selected GitHub source ranges on `ormastes/simple:release/1.0.0`, split `ormastes/simple-os:main`, code search on core main snapshot 618a4fe0f87656663c2206926590f6336f946b6f, and the saved unified SDN, shared daemon, SimpleOS P0/P1 plans. **S** = source seen, **P** = plan/partial, **R** = earlier reported test, **U** = unverified/no proof found, **N** = new proposed integration. This was a read-only audit. No network, disk or boot changes were made.

| Feature | Existing evidence | Status | Next work |
|---|---|---|---|
| Orchestrator controller, remote workload | [controller CLI design](https://github.com/ormastes/simple/blob/618a4fe0f87656663c2206926590f6336f946b6f/doc/05_design/orchestrator_controller_cli.md), [metadata guide](https://github.com/ormastes/simple/blob/618a4fe0f87656663c2206926590f6336f946b6f/doc/07_guide/app/orchestrator_local_metadata.md) found by main search. Metadata source merged, compiled verification awaited in guide | S/P | Extend actual resource controller, do not create second scheduler. Use existing host identity, journal, typed operation and authenticated transport. |
| Remote service install | [host_linux_service_install_v3.spl](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_sync_mut/orchestration/host_linux_service_install_v3.spl) 0e9f983 uses protected root/owner policy/signed enrollment | S | Wrap via Plan 1. Enroll after first boot with fresh epoch and proof. Diskless clone machine ID cannot be reused. |
| Remote execution completion | [remote completion plan](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/doc/03_plan/agent_tasks/simple_orchestrator_remote_completion.md) 89ee3d2 AWAITING_VERIFICATION, [shared daemon plan](https://chatgpt.com/library?file_id=libfile_fde3_f-51685c5606f88191b5b48dc43ce62837_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) | S/P | complete actual controller → agent → evidence. No source runner or fake provider evidence. |
| Unified IaC/Orchestration SDN | [saved unified SDN plan](https://chatgpt.com/library?file_id=libfile_a991b2e713b08191840006b0cb8a29ed&account_id=personal) existing strict canonical SDN parser, resource schemas and partial controller | S/P | Extend strict (apiVersion, kind) dispatch with host/boot/storage intent. No new YAML/DSL parser. |
| USB / disk image installation | [core usb installer](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/installer/usb_installer.spl) 06250da and [split installer](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/installer/usb_installer.spl) d1bc71d. Early sample disk discovery and text partition plan observed. Main source search also found image builder, binary reader and signed catalog receipt contracts. | S/partial | Real disk discovery, admitted binary image + safe writes, GPT, bootloader, readback and boot verification. Reuse later transaction APIs. Do not infer actual writes from plan file. |
| SimpleOS existing fleet administration | [fleet_admin_service.spl](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/server/fleet_admin_service.spl) 25dface models unattended profiles, first boot, idempotent revision/config | S/P | Make actual enrollment and durable state, real installer/cloud-init integration, native host proof and shared CLI/TUI/web. |
| PXE-assisted board bring-up | [UP Squared research](https://github.com/ormastes/simple/blob/618a4fe0f87656663c2206926590f6336f946b6f/doc/01_research/local/up_squared_apl_simpleos.md) notes board-side PXE/SSH deploy helper absent at audit, [feature requirements](https://github.com/ormastes/simple/blob/618a4fe0f87656663c2206926590f6336f946b6f/doc/02_requirements/feature/up_squared_apl_simpleos.md) excludes PXE from that lane and requires explicit identity-bound NVMe provisioning | P/U | Isolated DHCP/iPXE/UEFI HTTP server and provisioning image. Retain board-specific approval and proof. No implicit firmware write. |
| Storage fabric | [storage_fabric_service.spl](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/storage/storage_fabric_service.spl) 98b64d6 models initiator/target, iSCSI/NVMe-oF/RDMA, stable identity/geometry, multipath and write epochs. Split repo equivalent path not found on main | S/model | Prove actual transport and persistent storage separately. Port through canonical split owner. Reuse S31 in [advanced plan](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/doc/03_plan/os/simpleos/simpleos_p2_p3_advanced_desktop_server.md). |
| Firmware & SSD health | [firmware service](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/firmware/firmware_update_service.spl) 3c63b6b health, update state, power checks. | S/P | health/resilience and approved FW lifecycle under Plan 1. Firmware not implied by boot provisioning |
| Network boot for multiple OSes, shared boot SSD and client SSD cache | No qualified integrated PXE→OS install→enrollment, SAN boot or client cache receipt found in audit | N/U | New orchestration resource, boot-serving provider, installer adapters, storage sharing/cache policy and qualification. |

Existing SimpleOS [P0/P1 foundation plan](https://chatgpt.com/library?file_id=libfile_fde3_f-76533fddf7048191b84b86efbdf2d7e3_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) already includes F03 instance-aware drivers and F04 boot/storage, F05 supervised service, F07 package lifecycle. P2/P3 S31 storage fabric / S32 distributed storage. Build on them. New tasks are host-level provisioning, boot transport, image targeting, shared boot/cache integration and receipts — not rewriting OS driver architecture. Existing `provision-xc-firmware.shs` is QEMU firmware provisioning, not fleet OS installer.

## 2. Deployment modes (explicit choice per host)

| Mode | Local disk | Network / storage | Persistence | Recommended initial use |
|---|---|---|---|---|
| **Rescue / discovery** | no writes | signed RAM image via PXE/UEFI HTTP. Ephemeral /tmp | none unless explicitly exported | inventory, hardware tests, first boot diagnostics |
| **Install OS locally** | designated SSD/HDD/eMMC, exact identity | download image/installer from boot server SSD cache, then native OS install | local disk. Network not needed for ordinary boot | primary default for Linux, Windows, BSD and SimpleOS |
| **Diskless image** | none | bootloader, kernel and initramfs with a shared read-only base on the SSD server | bounded RAM overlay and dedicated remote data per host | lab/CI, reproducible Linux or qualified SimpleOS |
| **Remote SAN boot** | none (or unneeded) | dedicated host iSCSI LUN. NVMe-oF later only on qualified boot stack | remote SSD volume, exclusive write ownership | lab with demonstrated OS + NIC + firmware support |
| **SSD-cache PC** | client SSD dedicated cache partition/device | image/content chunks read from server. Local read-through immutable cache plus distinct writable state | cache disposable. State persistent on configured backing | faster repeated boot, labs with small SSD |
| **Local installation seeded/cached** | local OS disk | download image once, local SSD content cache aids install and updates | local OS, normal offline use | preferred ordinary workstation |
| **Advanced remote block write cache** | dedicated cache device with journal | OS-qualified block cache above remote volume | remote source of truth. Semantics depend on cache | P3 opt-in, never default. Write-through first, write-back only with proven recovery |

"Shared boot" means sharing the immutable base or installation media, not allowing multiple PCs to write one root filesystem/block LUN. For a common Windows image, each machine receives a separately generalized and licensed installation / private volume. Do not promise Windows generic diskless boot via Linux NFS root. "SSD cache PC" can mean server SSD image acceleration or a local PC SSD cache. Both are supported modes as above. Local cache is optional and must not be confused with an OS disk selected for overwrite.

## 3. Architecture — existing orchestrator controls, separate providers own effects

```mermaid
flowchart TB
  UI["Orchestrator CLI / web / TUI"] --> C["Existing controller + strict SDN resource dispatch"]
  C --> J["ProvisionJob state / existing durable operation journal"]
  C --> I["Host inventory + profile / capabilities"]
  C --> P["Boot provider + signed one-time policy"]
  C --> S["Storage allocator + identity/lease authority"]
  C --> A["SPM + Universal Installer after enrollment"]
  P --> B["UEFI HTTP / PXE → signed iPXE / loader"]
  P --> H["HTTPS artifact / image server"]
  S --> SSD["SSD content store / RO base / per-host volume"]
  B --> R["Provisioning environment on selected host"]
  H --> R
  SSD --> R
  R --> D["Identity-bound native OS install or network mount"]
  D --> E["First boot: authenticated agent enrollment"]
  E --> C
  A --> E
```

- **Core simple** extends existing orchestration resource schema, journal, transport, enrollment and host identity. Add `ProvisioningPortV1` under appropriate existing orchestration owner, not new scheduler or second host daemon. Plan 1 provides boot/storage server daemon package and native service wrappers. Plan 2 fetches approved image/boot kit and package graph. Images may be vendor media with licensing boundaries, not arbitrary software artifacts.
- **SimpleOS** owns selected driver, network stack, loader, GPT/FS/device grants and native install service. Low-level storage/NIC in MDSOC, bounded DMA/page ownership, no network control/UI parsing in IRQ/queue paths. MDSOC+ user-space provider composes boot profile and storage. Never bypass exokernel grant/IOMMU or invent a kernel-level package authority. Hosted OS providers use existing robust SOSIX APIs and OS-native mechanisms.
- **Boot-server components** DHCP integration (existing campus/router DHCP remains owner. Isolated provisioning DHCP or proxyDHCP opt-in), TFTP first-stage only where required, UEFI HTTP or HTTPS content service, boot menu, signed image registry/read-only store, native provider adapter, lease allocator, status/logs. Start on existing Ubuntu host using vendor/upstream standard services via typed adapters (dnsmasq/KEA if approved, iPXE, HTTPS, LIO/tgt or distro-supported equivalents), no raw reimplementation before functional qualification. Replace provider internals with Pure Simple progressively behind same contracts after interoperability/perf tests. Windows/BSD clients/helpers as separate support rows. Mac provisioning server role possible with proper entitlement but no claim of arbitrary Mac baremetal install.
- **Storage server** separate OS-level disk ownership, explicit exports and initiator ACL. Target appliance could use Linux, BSD or SimpleOS when qualified. No raw access by controller or ordinary client. No dependence on orchestrator to continue existing mounted storage data plane. If control plane down, existing authorized leases follow fixed safe policy. Monitoring, backups, key store, separate admin plane.
- **simply** release/status projection. No privilege. Native OS installers own setup. Orchestrator gives an admitted profile and evidence, not a remote shell string. Provisioning server itself deployable/uninstallable through Plan 1 (with safeguards during active leases).

## 4. Resource/API design (proposed, existing SDN grammar)

Keep `apiVersion/kind/metadata/spec` from unified IaC. Add strict versioned dispatcher for each kind and update ResourceList only if existing implementation supports/authorizes it. Reject unknown fields, contradictory modes, duplicate IDs, unresolved links and unbounded lists. Schema names illustrative.

| Kind | Role and key fields |
|---|---|
| HostInventory | stable physical host ID, display label (CPU/core/thread/RAM/OS), architecture, NIC MAC(s) inventory hints, NIC/UEFI/TPM capabilities, authorized BMC/controller ref, stable disk inventory, last observed generation. Never classify by label alone |
| BootServer | designated interface/VLAN, DHCP owner/integration mode, HTTPS trust root, admitted loader versions, content-root ID, allowed host set, capacity, service lifecycle |
| OsImage | OS family/release/arch/UEFI/security, vendor origin, allowed license/distribution policy, immutable digest/length, signed manifest, installer type & required drivers |
| BootProfile | selected image and boot mode, signed config reference, local volume policy, per-host volume template, network profile, post-boot SPM lock, explicit approvals |
| StoragePool | stable SSD IDs/geometry, pool/backend, health, quotas, snapshot policy, replica policy, encryption, no implicit format |
| HostVolume | host identity, unique LUN/volume, backing image/overlay, fs/block geometry, writer fencing epoch, ACL, persistence and backup policy |
| CacheProfile | server content cache / client content cache / OS-native block cache, device ID, max bytes, digest index, read-only/writethrough/writeback policy (last advanced only), offline policy |
| ProvisionJob | host ID, profileDigest, imageDigest, inventory generation, exact disk authority, job ID, fencing epoch, state/results, approval ref and deadline |

```sdn
apiVersion: orchestration.simple/v1
kind: BootProfile
metadata:
  name: linux-lab-local
spec:
  os_image_ref: ubuntu-lts-x86-64-approved
  mode: install_local
  boot_server_ref: lab-boot
  target_disk_ref: inventory:lab-node-01:designated-lab-ssd
  disk_write_policy: explicit_approval
  boot_after: local_disk
  post_boot_package_lock: lab-node-packages.lock.sdn
  state_policy: preserve_unless_explicit
```

Literal identifiers are examples only. Disk refs resolved to real stable identity through protected inventory and rechecked on writer host. SDN cannot grant raw-write authority. Separate discovery profile is default and never changes disk. `cacheProfile` reference required for cached mode. Cache device must not be root, mounted, holder/member of an unrelated pool or chosen install target without explicit profile. A dry-run returns target geometry and effect list, never configures DHCP, changes boot order or allocates destructive volume.

```text
BootProviderV1: inspect(host) -> Capabilities; prepare(verifiedImage, bootProfile) -> BootPlan;
  armOneTime(authorizedPlan) -> BootLease; observe(bootLease) -> BootEvidence; revoke(bootLease)
OsProvisionProviderV1: discover(target) -> DiskInventory; buildPlan(profile, inventory) -> ProvisionPlan;
  apply(approvedPlan, boundDeviceHandle) -> ProvisionReceipt; verify(bootEvidence) -> InstalledState
StorageProviderV1: inspect(pool) -> PoolHealth; allocate(approvedHostVolume) -> VolumeReceipt;
  attach(lease, boundInitiator) -> VolumeBinding; snapshot/restore(approvedPlan) -> Receipt;
  fence/revoke(lease) -> VerifiedAbsence
InstallProviderV1: Plan 1 — after successful OS first-boot enrollment only.
```

Existing distributed-operation journal and host identity owners store durable control state. Actual disk/write/boot/storage server has its own journal/receipt. Signed plan digest, short-lived one-use nonce, target host, image/version and fencing epoch, current inventory generation bind boot lease to exact hardware. MAC/IP/hostname are discoverability hints, not credentials. Trust pre-OS environment via signed loader/image, secure boot where supported, TPM measured identity or approved enrollment challenge. Avoid insecure environment secrets in iPXE script, DHCP or kernel cmdline. HTTPS with trusted CA/pin where supported. If TFTP initial stage unsigned transport, authenticated signed boot chain still required. If no trusted chain, mark lab-only and refuse production. Legacy BIOS only isolated lab.

## 5. Host provisioning and native OS adapters

### 5.1 State machine / lifecycle
Enroll inventory (read-only) → resolve profile and artifacts → verify exact signed image → capability and disk inventory → preview writes/volumes/network effects → explicit approved one-shot plan → allocate boot lease → boot discovery/provisioning agent → revalidate target identity (including serial/WWN, capacity, firmware/slot, mount/holder/root/swap state, generation) → stage + verify bytes → install OS or attach dedicated network volume → boot installed target → check actual OS build/release/kernel, device/network/boot health → first-boot authenticated enrollment with unique identity → SPM/package deploy and service health → commit fleet desired revision. Revoke boot lease, retain logs and recovery record.

- Unknown host gets no destructive profile, no autonomous WOL/BMC reboots. Optional BMC Redfish or vendor IPMI and Wake-on-LAN only with authorized physical host mapping and explicit operation. SSH/WinRM only after trust establishment. Existing OS may request one-time boot entry if supported. BMC/manual firmware boot otherwise.
- Installer writes only selected disposable/authorized device. Never assume /dev/sda, disk 0 or a fake vda. Reject root/swap/mounted/holder/pool, changed serial/size, existing data requiring retention policy, untrusted image and stale plan. No direct SSH pipe into raw disk. Stage and verify on writer. Approved recovery media independent of network. Full readback for fixed image writer, or native installer receipts and post-boot checks for filesystem installers. Where write fails, no pretend atomic rollback. Classify needs recovery and require safe re-admission. UEFI boot order one-time, clear provision intent before normal boot. Avoid boot loop.
- On first boot generate unique machine identity/keys, redeem one-time scoped enrollment bound to host and image. Never include shared host secret or private SSH key in golden image. Protect Windows/Linux/BSD machine-specific secrets and licensing. Existing controller validates peer identity and fresh epoch before scheduling. Native useful action and Plan 1 daemon service verification mandatory. If enrollment fails, do not blindly reinstall.
- OS release and architecture independent from orchestrator host OS. Record host CPU/core/thread/RAM and interface. Display name e.g. `xeon-64thread-128g-linux`, `amd-32thread-64g-win` only examples. Don't invent hardware actually present. Existing users may add inventory by GUI/TUI or read-only discovery. Default local host. Approval includes exact host + disk/pool + image digest, expiry, operation, backup/retention policy.

### 5.2 OS target support matrix

| OS | Initial provisioning method | Network/shared-root modes | Acceptance |
|---|---|---|---|
| SimpleOS x86_64 UEFI | existing image builder / install media + signed provisioner. GPT/ESP/native fs/boot config. Native installer with actual disk capability | first RAM boot, then remote image RO + per-host writable state only after NIC, block/fs, early-boot provider verified | QEMU q35/OVMF with VirtIO + NVMe/network. Boot from installed SSD alone. NIC/driver grants, file write/read, pkg/process manager, first-boot agent |
| Ubuntu/Linux x86_64 first, ARM64 next | distro-supported autoinstall/cloud-init, signed kernel/initrd/ISO, native partitioner. Later Debian preseed/other distro adapters (Fedora Kickstart) | kernel/initramfs with NFS root/overlay or iSCSI. Dedicated LUN, network recovery. Native local SSD cache | installer complete, reboot without PXE for local mode, unique machine ID, SSH/agent + package install |
| Windows x64, ARM64 separate | authorized installation media and custom WinPE + supported Setup/DISM/unattend on permitted license/build. Inject required NIC/storage drivers, UEFI/GPT/WinRE, minimize secrets | local install preferred. ISCSI boot only if exact Windows edition, firmware/NIC/boot and licensing supported and qualified. No generic Windows NFS boot | OS activation/edition policy, OOBE/unattend, new unique identity, native service enrollment, reboot / update. Test Secure Boot and TPM |
| FreeBSD amd64 | supported FreeBSD loader / PXE, bsdinstall and version-specific install config. GPT/ESP/UFS/ZFS as supported | NFS diskless or qualified iSCSI, isolated writable root/var/etc | first boot, device/net, pkg, rc.d and orchestrator agent |
| OpenBSD/NetBSD | per-OS netboot/autoinstall and its own image, architecture, partition and security contract | supported diskless path only if independently tested | no FreeBSD pass inherited |
| macOS | Not in requested baremetal target list. Host may serve builds/provisioning. Future Apple-approved fleet provisioning/MDM separate | not generic PXE macOS setup | explicit separate plan if wanted |

Microsoft's current WDS support documentation says Windows 11 installation-media boot.wim / WDS-mode Setup workflow is no longer supported. Use approved custom WinPE workflow rather than assume old WDS turnkey. Ubuntu/FreeBSD use vendor-supported install methods, local mirrors with original media verification. Do not redistribute proprietary Windows images publicly. License and user-vendor media channel required. Unattend secrets use permitted secure first-boot enrollment, not password embedded in published answer file. UEFI Secure Boot keys controlled by actual hardware owner. Never disable security or flash firmware automatically to make provisioning work.

## 6. SSD server and shared network boot / cache PC design

### 6.1 Three storage planes, separate ownership
1. **Boot artifacts and OS image library**: immutable content-addressed SSD objects (image digest + verified size), signed index, HTTPS range/resume, dedup by content, cache admission, bounded parallel fetch and eviction. Read-only base images pinned by boot profiles and active leases. Retain known-good recovery images. Local copy for offline provisioning where approved. Same shared object may serve thousands. Not writable.
2. **Host writable state or dedicated block volume**: one per physical host / VM, independent OS licensing/config, snapshot/backup policy, encryption and tenant ownership. Linux/FreeBSD diskless RO base + host-private overlay (separate root state + persistent home/data). For SAN boot, one private LUN/image per host backed by SSD pool, thin provisioning and clone snapshots where qualified. Native target provider supplies real iSCSI target and initiator. Independent check of stable device ID, capacity, block alignment, unique writer, session ACL, sync/flush semantics. NVMe/TCP and optional RDMA after real transport qualification. IPXE iSCSI boot first due wider boot tooling, no assumption UEFI NVMe-oF boot available. Shared application/data filesystem separate, use explicit multi-client fs export/locking. Never multiple writable root LUN attachments.
3. **Client local SSD cache**: prefer immutable content chunks keyed by cryptographic digest plus image/version/namespace, index generation, verify before reuse. Read-through boot image cache inside signed early boot environment. Local cache SSD is optional/explicitly designated, no implicit format. Evict only unpinned chunks, bounded quota and reserve space. Cache cannot be only copy of data. Local OS install and local cache can coexist with separate partition or device when planned. Cache encryption/tenant isolation where applicable. For diskless boot, client starts with network loader or local trusted recovery kernel. A cached image still needs validation and authorization, and no stale write lease.

```mermaid
flowchart LR
  Base["SSD server immutable image A"] --> H1["PC A cache / RO base"]
  Base --> H2["PC B cache / RO base"]
  Base --> H3["Diskless PC C"]
  H1 --> W1["Private A overlay or LUN"]
  H2 --> W2["Private B overlay or LUN"]
  H3 --> W3["Private C overlay or LUN"]
  W1 & W2 & W3 --> Snap["Per-host snapshots / backup"]
```

### 6.2 Cache consistency and failure rules
- **Server cache** · cache only verified image bytes, content hash + release manifest. Miss downloads once. Concurrent clients join single fetch, not each duplicate. Pin active deployment image. Quota/eviction not affect current mounts. Replica/backup is not cache. Cache metadata atomic, fsync, recovery scan and hash mismatch quarantine.
- **Client read-through** · use manifest chunk digests and exact image revision, verify local chunk on read (or cryptographically authenticated filesystem plus independent integrity policy). No stale cache across revoked image or new version. Start with fixed immutable chunks (e.g. 1–4 MiB provisional size) then tune. Keep writable overlay independent. Cache unplug/loss degrades performance or falls back to network, never causes loss of host state. Offline operation allowed only for explicit complete admitted local image and defined local state policy. Diskless remote writable root cannot safely continue on stale data.
- **Remote block cache** · default no block write cache or OS-supported write-through. Acknowledge writes only according to backing-device durable flush/FUA semantics. Read cache invalidation when generation changes, exclusive writer lease and host fencing. Linux dm-cache or equivalent native provider only where target-compatible. Explicit device identity and backing. Windows/BSD/SimpleOS require their own qualified native cache adapter. P3 write-back only if durable journal, power-loss protection, recovery/replay, flush/barrier, ordering and ambiguous-write detection proven. On network loss freeze/fail according to policy rather than acknowledge lost writes. No automatically converting read-only SSD into writable block cache. Do not retry ambiguous write across path failover. Use existing storage fabric write-epoch design.
- **Storage health:** monitor SSD endurance, SMART/health, temperature, spare capacity, data errors, pool usage, degraded paths, queues. Maintain reserved free space. Bounded retries and admission quotas. Snapshots/replication tested separately, encryption keys external to logs. Apply Plan 1 firmware gate, no auto FW flash from health alert. Cache TTL not a security authorization. Revoked lease must fence old writer before reassignment.
- **Server layout example**: system disk separate from boot object SSD(s). Separate pool or dataset for per-host volumes and backups. RAID/mirror choice depends on actual SSDs, workload and backup goals. No assumption of user's disk count. Optional server network redundancy/replication P3. No promised HA from single SSD server.

### 6.3 Practical capacity, performance and measurement
Quantities below are examples, not hardware measurements. For N hosts, base image size B, unique base count K, private changed data H_i, snapshots S, storage metadata headroom R, plan usable SSD bytes approximately K×B + sum(H_i) + S + R. Without sharing base, N×B. E.g. 10 PCs, one 30 GiB base, 10 GiB private data each → 130 GiB active logical payload vs 400 GiB fully copied before snapshots/headroom. Actual allocation differs with filesystem, thin provisioning, compression, dedup and reserved space. Local client cache 32–128 GiB illustrative only. Actual quota from inventory, not a minimum. Do not fill boot/root or cache partition. For network throughput physical upper bound: 1 Gb/s = 125 MB/s, 10 Gb/s = 1.25 GB/s line-rate before protocol/CPU/disk overhead. Ten simultaneous 10 GiB payload pulls on 1 Gb/s shared uplink have ideal floor ~14.3 minutes without reuse. Actual slower. Measure with concurrent cold/warm boot batches, HTTP bytes, local hit ratio, server IOPS, p95 latency and CPU/RSS, NAND writes/endurance. No unmeasured speed promise.

Provisional network NFR (calibrate with pinned VM/physical host): first-stage discovery p95 ≤ 5 s on controlled LAN. Cache hit avoids content network fetch other than metadata check, 10 simultaneous clients remain bounded and fair, no cross-host write exposure. Boot/reinstall idempotent and no state mutation on identical desired revision. Measure end-to-end time for local SSD install and network diskless separately. Compare cold vs warm byte counts, server bottleneck, boot-to-agent and app install time. Optimize with image chunk caching and read-only base first. Not ad hoc risky write-back.

## 7. Setup UX / proposed commands

```text
orchestrator provision doctor
orchestrator host discover --read-only --network lab
orchestrator host inspect <host-id>
orchestrator boot-server plan --config boot-server.sdn
orchestrator boot-server apply --plan <file> --approve <digest>
orchestrator image import --manifest os-image.sdn --verify-only
orchestrator storage pool inspect <pool-id>
orchestrator storage volume plan --host <host-id> --profile <profile>
orchestrator provision plan --host <host-id> --profile <profile-id>
orchestrator provision apply --plan <file> --approve <digest>
orchestrator provision status <job-id>
orchestrator provision cancel <job-id>        # safe boundary, not arbitrary write interruption
orchestrator cache inspect <host-id>
orchestrator cache repair <host-id> --dry-run
orchestrator host packages apply --lock <path> --dry-run
```

Commands are proposed. Map into existing compiled CLI and SDN reply protocol. GUI/TUI/web common interface via existing Caret/Orchestrator infrastructure: select host (default local for ordinary jobs, no default install target). Tab Host Inventory / Boot Profile / Storage & Cache / Preview / Jobs & Evidence. Show serial/capacity, mode, partition effects, boot source, selected image, estimated bytes, data-retention/backup, approval requirement, health, blocked steps. Read-only report can run without admin. First-run wizard: check local server OS/tooling and NIC/ports → select isolated VLAN or existing DHCP integration → pick trusted image source → set SSD pool read-only inspect → stage boot server daemon through Plan 1 → test one QEMU client → admit real host separately. Never enable rogue DHCP on user LAN, advertise unapproved subnet, assume IP/host or change existing gateway. Ask actual network operator for scope and permission. Support skill `orchestrator-provision-setup` as guided read-only setup/template/diagnostic (future repo addition), not hidden credentials or autonomous wipe.

### 7.1 Three reproducible PC profiles

Give the operator one setup page with fields for the identity of the selected machine, firmware and network capabilities, OS image digest, storage mode, private data volume, cache device, boot priority and post-boot package lock. Disable irrelevant fields when the mode changes. Recompute the plan digest and drop old approvals on every material change. The following identifiers are proposed schema values. The names refer to a disposable VM lab.

| Setting | A. No local drive | B. SSD for cache only | C. Local installation |
|---|---|---|---|
| Mode | `diskless_image` | `diskless_cached_image` | `install_local` |
| First-stage boot | Network every boot | Network every boot | Network for setup, local boot thereafter |
| OS image | `lab-linux-r1` | Same digest as A | Approved installer for the same OS |
| Writable OS overlay | RAM with a hard quota | RAM with a hard quota | Installed filesystem |
| Home and service data | `state-a`, required and private | `state-b`, required and private | Local or separately approved data service |
| Permitted client disk | None | Only the pre-enrolled cache volume | Exact approved install target |
| Lost local disk | No effect | Boot cold from server without initializing a new disk | Recovery or reinstall from backup |
| Lost server | Can no longer assume root misses or private state can be served | Same. A warm but incomplete cache gives no offline guarantee | Local OS can boot if it has no mandatory remote dependency |
| Recommissioning | Unbind profile and revoke host grant | Same, optionally discard only the owned cache | Remove fleet ownership independently of any wipe |

```sdn
apiVersion: orchestration.simple/v1
kind: BootProfile
metadata:
  name: lab-linux-cache-b
spec:
  mode: diskless_cached_image
  boot_server_ref: lab-boot
  os_image_ref: lab-linux-r1
  host_ref: lab-guest-b
  state_volume_ref: state-b
  state_policy: require_private_mount
  root_overlay: bounded_tmpfs
  cache_profile_ref: verified-chunks-b
  cache_missing: continue_without_cache
  disk_write_policy: enrolled_cache_only
  boot_after: network
  post_boot_package_lock: lab-node-packages.lock.sdn
```

For guest A set mode to `diskless_image`, bind A's host and state, remove both cache fields and set the disk policy to `deny_all_local_writes`. For C use §4 and a separately reserved virtual disk. Reject an install disk reference in either diskless profile. Bind B's cache profile to the exact device and partition identity, minimum capacity, cache format and write quota. Initial cache preparation requires a separate approved operation. If the partition has changed owner, disable caching and report the conflict. Do not initialize replacement media implicitly.

### 7.2 Install and operate the boot service with SPM

1. **Install the controller and content service.** Resolve proposed role packages `boot.catalog`, `boot.objects`, `boot.network` and optional `boot.storage` through Plan 2. Package names are provisional. A deployment may host multiple roles in one service when they share a trust level. Register long-lived owners through Plan 1. Keep DHCP and power controls disabled during setup. Host the console on the administration origin and keep the read-only image origin separate.
2. **Verify the SSD server.** Inspect physical volume health, available space, snapshot reserve, backup destination and link capacity. Preallocate an image pool and separate per-host data quotas. Reject a shared writable root. Import the signed immutable release, verify cold reads including the last partial chunk, validate an authenticated state mount and snapshot a test volume. Run the loss and restore fixture before assigning permanent data.
3. **Integrate with the authorized DHCP owner.** Export a scoped candidate mapping, dry-run it and test a single canary VM on the isolated segment. Keep a rollback copy. Do not take over address service when the existing DHCP owner can provide boot mapping. Require a trusted boot chain before a destructive job becomes eligible.
4. **Pair and enroll.** Display a pending machine under an inventory label such as `xeon-64thread-128g`, show its authenticated hardware identity and confirm the intended host. The CPU label is convenient for people and never used as the ownership key. For firmware with only one-time override support, require explicit proof of a persistent network boot order for diskless profiles. Prevent a local-install job from rearming itself after reboot.
5. **Apply packages consistently.** For diskless hosts include stable tools in a newly built immutable base where possible. For per-host variations use a signed persistent generation on the private volume or a reproducible boot-time projection from the lock. Verify manifests and ABI before mounting executable content. Keep durable package receipts and config on the private volume. On every boot recreate the transient service bindings from desired state. Avoid writing only into tmpfs and claiming permanent installation. A missing state mount blocks the affected service.
6. **Roll out by generation.** Publish R2 alongside R1. Reboot a canary, check image identity, package lock, private state schema and service probes. Expand only while the declared bandwidth, health and free-space budgets hold. Rollback selects R1 on the next safe boot after checking state compatibility. Keep both content generations pinned while a client can still issue a read. A state schema downgrade requires its own restore plan.
7. **Retire safely.** Stop new assignments, revoke unused boot grants, drain clients, release exports after fencing and preserve backups. Restore only the DHCP changes owned by this deployment. A boot-service uninstall is blocked while assigned hosts depend on it. An unenrolled host's private data remains retained until a separate deletion decision.

### 7.3 Implementation ownership and order

Check [the split Orchestrator package](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/packages/simple-orchestrator/package.sdn), [controller commands](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/orchestrator/controller_service_command_v3.spl) and [host service](https://github.com/ormastes/simple-caret-suite/blob/6adcb8edf739c69eb9781d5821d87177debd0cb4/src/app/orchestrator/host_authenticated_service_v6.spl) against the release routes in §11. Keep the core contract and shared libraries aligned with the pinned SDK. Implement product commands in the owning checkout selected by that release, then retain a compatibility entrypoint in the other tree. One journal owns a physical host. A migration must preserve operation IDs and fencing epochs.

The work-package numbers in §9 organize ownership. After NB-02 the Linux VM diskless prototype in §§11–13 can run in parallel with local-install work. Start with a verified whole-image RAM boot. Add on-demand reads and the local cache once hashing, range validation and durable private state have independent tests. A prototype pass is only a prerequisite for the corresponding release gate. It provides no evidence for SAN boot or another OS.

### 7.4 Background checks on managed hosts

Use the same next-start suggestion policy as Plan 1 §6 and Plan 2 §§3.4–3.5. A provisioning agent never prompts a user before boot or blocks the first usable desktop. Begin metadata checks after the agent is ready, its state volume has been verified and the foreground setup flow has finished. Run one jittered check per fleet release channel at the controller. Fan out the signed catalog revision through existing host heartbeats. Per-host comparison respects the pinned release, effective OS, architecture, policy group and maintenance window.

| Managed target | Persistence and user experience | Authorized upgrade |
|---|---|---|
| Local PC, user-owned app | Private launch cache. Suggest via GUI or interactive stderr on the next launch. | Original SPM or native owner. Show the relevant package plan. |
| Fleet-managed daemon | One pending candidate in controller inventory. Show on the next authenticated operator session. | Stage, drain and switch with Plan 1. Respect dependencies, service leases and availability budgets. |
| Diskless or SSD-cache-only PC | Keep installed identity, seen notice, snooze, skip and pending update on the authenticated private volume or in the controller per principal. Never keep these only on tmpfs or disposable cache. | An immutable base app changes through the next signed image. An independently mounted user package may use SPM if the policy permits it. Never patch a shared root, cache chunk or verified boot image. |
| Boot or storage server | Notify a fleet administrator once for the affected host group. Show active clients and pinned release generations. | Drain deployments, demonstrate failover or obtain an approved outage window. Keep active images and mounts available until dependent readers release them. |

Check available metadata in the background only. A proposed new base image on first login produces no same-session suggestion. On next eligible login show **Review fleet update** to an authorized operator or **Managed by administrator** in the user's status view. On approval reserve capacity, roll out to one canary, reconcile boot ID, signed image digest, package lock, private data and useful service operation, then advance the next cohort. If health fails, halt new assignments, retain prior immutable content and select the previous compatible generation at a safe boot. Shared storage schema recovery is a separate decision.

**Acceptance.** Boot two VMs on R1, discover R2 after readiness, erase only B's disposable cache, then reconnect both. Confirm one operator suggestion, independent user preferences, no boot-time network dependency on the update feed and zero unsolicited reboots. Upgrade only the canary and fault its application probe. The second machine must remain on R1 with its own data. Repeat successfully and ensure both machines stop suggesting R2 after the controller verifies the real installed generations.

## 8. Failure, authorization, testing and release evidence

Security: separate network provisioning VLAN/control/storage plane, authenticated enrollment, TLS/pinned boot manifest, trusted loader signature, allowlist hosts, short leases, no broadcast secrets, least privilege BMC/target credentials. Restrict DHCP/TFTP interface, firewall exact owned service rules. Address collision checks. NFS/iSCSI authentication alone may not encrypt data. Use isolated network and supported authenticated/encrypted transport appropriate to data. Audit records redact secrets. SSD server loss: stop new boots/allocations, keep local-installed hosts operational if network not required. For diskless state, OS-specific safe read-only/freeze/error behavior, do not claim offline operation. Restart controller reconciles journal and exact provider observation, does not re-run destructive step. Revoke abandoned boot policy and unused volumes with receipts, never auto-delete host data. Decommission explicitly with preserve/export and snapshot retention. Native OS install "uninstall" means separately approved decommission/reimage, not delete an OS from a running root.

| Test lane | Proof / fail case |
|---|---|
| Contract/SDN unit + model | strict validation, kind/OS/mode/cap mismatch, approval expiry, stale serial, nonce replay, wrong image hash, unknown host, duplicate mount. TLA+/Lean candidate invariants for one owner/fencing/no-write-without-approval |
| QEMU isolated network | no host NIC DHCP interference, signed stage, guest DHCP/HTTP boot with OVMF or supported firmware, unknown client read-only/denied, repeat job no extra mutations |
| Native install OS | SimpleOS/Linux first, Windows/custom WinPE, FreeBSD, later others. Real disposable target, post-boot without PXE for local mode, exact target receipts and app/library/daemon useful tests |
| Shared boot | two or more VMs/hosts boot same base read-only, independent writable overlays, private data and unique identity. One client cannot attach another LUN or alter base |
| SAN target | native LIO/qualified provider with exact initiator, disconnect/reconnect, fencing prevents double writer. No ambiguous write replay. Reboot and verify filesystem consistency |
| SSD cache | cold/warm bytes and latency. Corrupt cache, removed device, low space, changed image, wrong host cache. Safe fallback, no dirty-state loss. Write-through flush and P3 write-back only simulation + recovery gate |
| Network failures | DHCP conflict, expired boot token, image partial/unavailable, wrong NIC or architecture, control-plane crash, storage server fail, agent unavailable. Safe operator recovery. No unauthorized target |
| Real HW | authorized spare host with explicit NIC/firmware/SSD inventory. Actual boot, disk readback/OS health, controlled restart, install run with owner witnessing. No destructive test on user data |
| Decommission | revoke boot lease, stop boot/storage daemons only after dependencies drain, detach volume only after fencing, retain data. Explicit separate approved purge |

Receipts: physical host ID, firmware/boot mode, NIC ID, OS + image digest, provisioning job/epoch, observed disk/volume stable identity and capacity, approved plan digest, actual write/readback evidence or native installer receipt, boot proof, native agent enrollment and package/app useful receipt. Screenshots of boot menu or plan file alone never PASS. QEMU proof not physical pass. Record separate boot server, storage server, client cache performance and provider versions. SSpec system tests run compiled products, current admitted source, no seed/source runner substitution.

## 9. Work packages / dependencies

| ID | Priority / owner | Implementation milestone & test |
|---|---|---|
| NB-00 | P0 orchestration + SimpleOS | Audit existing resource/daemon/host/storage/image paths, align with signed catalog and split cutover. Freeze support matrix, no duplicate owners. Inventory current test receipts |
| NB-01 | P0 controller | Typed BootProfile/OsImage/HostInventory, dry-run, plan digest and explicit approval, existing journal/host identity. Unit/fuzz: no write with stale/unknown target, idempotent concerns. |
| NB-02 | P0 host provider | Plan 1 boot server daemon package + QEMU isolated VLAN. Validated boot artifacts, HTTP/PXE first stage, signed rescue/discovery image. First guest boots without disk write. |
| NB-03 | P1 OS providers | local native Linux and SimpleOS installation on disposable disks. Rework actual SimpleOS discovery/GPT/write/readback using existing F03/F04. First boot enroll and run SPM app/service. |
| NB-04 | P1 OS providers | Windows qualified custom WinPE, FreeBSD bsdinstall. Images/versioned drivers and licenses. Native reboot, useful operation, exact health receipt. Extend other Linux/BSD later. |
| NB-05 | P1 storage provider | dedicated SSD image content store, immutable object/manifest, quotas, server boot cache, per-host snapshots/volume. Two VM clients boot shared RO Linux base/private overlay, no cross-write. |
| NB-06 | P2 storage/host | iSCSI target/initiator boot lane, private LUN identity, leased exclusive writer, real diskless Linux/FreeBSD, SimpleOS after actual transport/boot stack. Windows explicitly capability-gated. |
| NB-07 | P2 cache | immutable local client SSD read-through cache. Named cache device safe setup, invalidation, warm/cold throughput plus unplug/full/corrupt tests. Server SSD and PC cache individually measured. |
| NB-08 | P2 orchestration | web/TUI setup, inventory CPU+RAM labels, first-boot enrollment, package locks, host monitoring and remote service install/uninstall through Plans 1–2. Unattended profile reapply no writes |
| NB-08A | P2 fleet update | Preserve notice and release identity off-cache. Verify one operator notice, isolated canary, health rollback and safe old-image retention. |
| NB-09 | P3 storage | optional NVMe/TCP, RDMA/multipath, redundancy, SSD health, OS-native write-through cache. Qualify consistency. Advanced write-back only after durability/recovery evidence |
| NB-10 | P3 release | real physical host and mixed-OS matrix, security review, independent receipts, backup/restore and documented blocked lanes. No release claim for unqualified hardware |

**Critical path** · UI-01 contract + SPM-I01 verified artifact → NB-01/02 isolated discovery → parallel NB-03/04 native install and NB-05 shared images → NB-06/07 SAN and cache → NB-08 management → P3 advanced. No dependency on public registry or mobile store for booting. Use approved offline artifacts. Work may proceed in parallel on independent providers, only shared contract owner changes the protocol. Reuse existing P0/P1, S31/S32, remote enrollment and release gates, map requirement IDs to existing tracking and avoid duplicate jobs. Done is an integrated system proven by native boot and package install, not just a boot-server plan, remote storage model or script template.

## 10. External implementation references
- [iPXE sanboot](https://www.ipxe.org/cmd/sanboot) supports iSCSI and other SAN boot URI modes. Actual firmware and OS compatibility is separate. [UEFI Network protocols](https://uefi.org/specs/UEFI/2.11/24_Network_Protocols_SNP_PXE_BIS.html), [netboot.xyz](https://github.com/netbootxyz/netboot.xyz) for boot-menu examples. Use authorized images.
- [Microsoft WDS boot.wim support](https://learn.microsoft.com/en-us/windows/deployment/wds-boot-support) — deprecated/unsupported installation-media WDS workflows on Windows 11. Qualify custom WinPE-based setup, not unsafe bypass.
- [Ubuntu autoinstall](https://canonical-subiquity.readthedocs-hosted.com/en/latest/), [FreeBSD Handbook](https://docs.freebsd.org/en/books/handbook/) (diskless operation with PXE), [Linux device-mapper cache documentation](https://docs.kernel.org/admin-guide/device-mapper/cache.html), [Linux NVMe target](https://docs.kernel.org/nvme/index.html). Pin specific versions/toolchain and provider-supported capabilities during implementation.
- [SimpleOS P0/P1](https://chatgpt.com/library?file_id=libfile_fde3_f-76533fddf7048191b84b86efbdf2d7e3_d42b59d4f8f08191864ae013c9e4242e&account_id=personal), [P2/P3](https://chatgpt.com/library?file_id=libfile_fde3_f-56a88c4fe7088191aae822aee96ca3b4_d42b59d4f8f08191864ae013c9e4242e&account_id=personal), [shared daemon](https://chatgpt.com/library?file_id=libfile_fde3_f-51685c5606f88191b5b48dc43ce62837_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) and [unified SDN](https://chatgpt.com/library?file_id=libfile_a991b2e713b08191840006b0cb8a29ed&account_id=personal).

**Assumptions and limits** · no current physical host inventory, NIC/firmware support, SSD capacity, subnet, account permissions or storage target configuration supplied for this plan. Initial host providers use qualified upstream standards rather than writing every protocol from scratch. Pure Simple replacements are incremental. All proposed new commands/resource kinds need existing schema/CLI validation. No actual network boot installation, firmware flashing, disk partitioning, account setup or remote configuration was performed.

## 11. Implementation blueprint for NB-00 through NB-10

The first end-to-end build should use one Linux provisioning server and two isolated x86-64 UEFI guests. Give one guest no disk and the other an empty disposable SSD image. Serve both the same read-only OS image. Persist each guest's user data in its own server-side volume. Delete the cache SSD between cold boots and verify that both guests still see their own files. Run permanent local installation on a **third** disposable guest so its disk policy can never be confused with the cache policy.

Sections 11–17 specify the proposed integration. Protocol details link to the primary technical references. Proposed defaults, commands, schemas, service identifiers and numerical budgets need measurement on the selected build. The source inspection below establishes which code can be reused. It provides no runtime, hardware or release qualification.

### 11.1 Source-level integration map

The pinned snapshots are [Simple 1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c](https://github.com/ormastes/simple/tree/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c) and [SimpleOS 69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664](https://github.com/ormastes/simple-os/tree/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664). The core inspection covered the orchestrator and installer directories, storage and server services, and filename inventories under the OS kernel, drivers, services, tools, libraries and ports. The code paths below were read directly. The two snapshots have different contents.

| Existing source and behavior | Implementation action |
|---|---|
| [Command dispatch](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/orchestrator/command.spl#L27-L80) already routes `host-linux-provision`, host enrollment and authenticated service operations. [Controller service](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/app/orchestrator/controller_service_command_v3.spl#L14-L62) uses an explicit command whitelist, pinned configuration and owned cleanup. | Introduce a `provision` command family, a typed decoder and a reusable controller-side job owner. Return `OrchestratorOwnedReplyV1` and retain cleanup obligations. Keep `host-linux-provision` for its existing service enrollment role on a running OS. |
| [Host Linux service installer](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/lib/nogc_sync_mut/orchestration/host_linux_service_install_v3.spl#L132-L233) checks enrollment epoch and carries explicit cleanup state. [FleetAdminService](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/server/fleet_admin_service.spl#L88-L147) stores node records, checks revision and detects identical config. | Make controller enrollment authoritative. Project the authenticated node and revision into the fleet service. Persist state and reload before reconciliation. A reboot with a new boot ID can reuse a valid host identity. A clone with a stale credential must re-enroll. |
| [Old installer entry](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/installer/usb_installer.spl#L137-L166) still chooses `disks[0]`. [F04 functions](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/installer/usb_installer.spl#L358-L509) separately revalidate the durable ID and attachment generation, write GPT via `BlockDevice` and build PARTUUID-based mount/boot configuration. [Split entry](https://github.com/ormastes/simple-os/blob/69cfe0ce788c8cc3eabf595b6fc4ec45e37ca664/installer/usb_installer.spl#L129-L159) also takes the first disk. | Route GUI, serial and remote requests through a single admitted F04 transaction. Add sector geometry, protected-device exclusions, open-handle identity checks, checked arithmetic and post-write validation. Enforce ESP size in integral alignment units. Test real filesystem creation, ESP files, boot entry and reboot independently. The in-memory recovery transition must be backed by durable effects and verification. |
| [Verified image owner](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/installer/verified_image_composition_owner_v1.spl#L1-L71) has a 32,768-sector limit. [NVFS image code](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/port/nvfs_image.spl#L1-L54) uses 512-byte sectors with DBFS backing. [Builder adapter](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/installer/image_builder_manifest_adapter_v1.spl#L1-L55) distinguishes marker-only and descriptor outputs. | Keep this **16 MiB** composition path for small materialized volume fixtures. Build a streaming block-backed producer for larger images with the same readback checks. Pin the bootable carrier, root image, EFI binary and signed manifest independently. Reject a FAT32 volume relabelled NVFS, unresolved descriptor or absent loader. |
| [x86-64 PCI VirtIO-net setup](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/kernel/net/virtio_net_pci_start.spl#L1-L8) arbitrates with the C driver. [Its current start path](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/kernel/net/virtio_net_pci_start.spl#L64-L90) expects PCI `1AF4:1000` and an I/O BAR. [Network IPC](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/drivers/virtio/virtio_net_service.spl#L49-L83) uses a device grant. | Record guest PCI IDs, BAR mode and driver owner. Qualify the matching transitional device first, then modern-only VirtIO separately. Quiesce firmware queues before native handoff. Prove receive, transmit, link and DMA ownership before accessing a remote root. |
| [DHCP utility](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/tools/net/dhcp_client.spl#L17-L89) uses fixed transaction and hardware identifiers. [Its command](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/tools/net/dhcp_client.spl#L134-L199) reports an offered lease. [DHCPv6 codec](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/netstack/dhcpv6.spl#L65-L123) handles option parsing. | Separate early-boot DHCP service from the sample CLI. Use real interfaces and transaction IDs, validate replies and the DHCP server identifier, enforce bounded decoding, apply the lease and route, and exercise renewal with two clients. Keep the boot-server DHCP backend independent. |
| [S22 pooled volumes](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/storage/pooled_volume_service.spl#L188-L272) model extent grants and quotas. [S31 submit_write](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/storage/storage_fabric_service.spl#L333-L404) journals a request and advances a simulated write epoch. [Extension journal](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/extension_job_journal.spl#L97-L142) holds records in an array. [Block health](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/services/storage/block_health_service.spl#L63-L154) distinguishes providers. | Reuse admission and state transitions. Wire real payload I/O, durable commits, target acknowledgments and cold-restart journal replay. Count an S31 write only after an independent reader sees the bytes following a flush. Reject fixture-only health data in live deployment. |

The split installer above lacks the later core F04 section. The core paths for `services/storage/storage_fabric_service.spl` and `services/server/fleet_admin_service.spl` were absent at those exact split paths during review. During migration, run the same conformance suite against the selected implementation, identify the authoritative repository per target and maintain only one physical writer.

### 11.2 Suggested build units and responsibilities

| Proposed module or provider | Input → output | Ownership and isolation |
|---|---|---|
| `common.contracts.orchestration.provision_v1` | Strict SDN → immutable plan, observation, receipt, typed errors | Reuse canonical parser, digest tags and release trust. Reject incompatible schema versions. No host I/O. |
| `app.orchestrator.provision_command_v1` and `nogc_sync_mut.orchestration.provision_owner_v1` | User request → policy decision and durable operation | Router, serialized host reservation, precondition checks, progress and recovery. Command handler has no direct disk access. |
| `boot.catalog` and `boot.objects` | Approved artifact + manifest → immutable object URLs and metadata | Read-only content service. Publish by digest, then atomically advance a release pointer. No signing keys on the web server. |
| `boot.network` and `boot.power` | Host policy → DHCP mapping or one-time BMC action | Generate validated configuration for the selected backend. Keep network and power authority separate from content serving. |
| `boot.agent` and `boot.cache` | Authenticated target intent → staged bytes, block reads, installer observation | Include minimal static runtimes in initramfs, WinPE or SimpleOS early userspace. Device permissions derive from the selected mode. |
| `boot.storage` | Volume request → bounded export, access policy and fencing receipt | Storage service alone maps host identity to backing volume. Isolate its management API from the client data path. |

Use Plan 1 service manifests for persistent server components and Plan 2 artifact resolution for boot kits. One server process can implement the catalog and immutable object routes. The DHCP, BMC and storage providers keep distinct privileges even if installed on the same machine. An SSD-less client needs the network stack, trust material, clock policy, client and rollback logic in its bootstrap bundle. Nothing needed to mount the root can reside exclusively inside that same root.

## 12. Boot protocol and control-plane contract

### 12.1 Packet routing and service exposure

Provision one isolated L2 segment first. Choose the existing DHCP owner's configuration, its authorized relay, or a dedicated test server. A proxyDHCP provider supplies boot information while the site's address server retains address allocation. Advertise only services supported on that segment.

| Flow | Transport | Required behavior |
|---|---|---|
| DHCPv4, client ↔ server or relay | UDP 68 ↔ 67, relay traffic per site | Recognize PXE/HTTP vendor class, architecture option 93 and iPXE user class. Use next-server and boot filename fields or configured options 66/67 as supported by firmware. Preserve ordinary address negotiation. |
| DHCPv6 when enabled | UDP 546 ↔ 547 | Use boot URL option 59, parameters 60, architecture 61, interface ID 62 where applicable. Retain router advertisements for default routing. Verify vendor support independently. |
| Optional PXE boot service | UDP 4011 where used | Restrict to the selected PXE discovery/negotiation backend. |
| Early TFTP | Initial UDP destination 69, then negotiated transfer IDs | Restrict read root to signed boot files, disallow writes, use a stateful rule for the negotiated transfer. Keep large OS payloads on HTTPS. |
| DNS, time and content | DNS UDP/TCP 53, NTP UDP 123 where configured, HTTPS TCP 443 | Use trusted name resolution and time bootstrap. An invalid clock blocks time-sensitive authorization until corrected using a trusted source. HTTP TCP 80 only for a deliberately selected public signed bootstrap path. |
| File or block storage | NFSv4 TCP 2049, iSCSI TCP 3260, optional NVMe/TCP 4420 and discovery 8009 by configuration | Permit only the protocol and target in the profile. NFSv3 also needs RPC services, including rpcbind and mountd. Pin and document ports if a boot loader needs them. |
| Management | HTTPS TCP 443 on separate management addresses, approved existing controller transport | Authenticate the agent and administrator separately. Limit Redfish to the BMC management network. Never expose the storage target admin API on a general web route. |

Sources for implementation include [DHCPv4](https://www.rfc-editor.org/rfc/rfc2131.html), [DHCP options](https://www.rfc-editor.org/rfc/rfc2132.html), [PXE options](https://www.rfc-editor.org/rfc/rfc4578.html), [DHCPv6](https://www.rfc-editor.org/rfc/rfc9915.html), [IPv6 boot options](https://www.rfc-editor.org/rfc/rfc5970.html), [TFTP](https://www.rfc-editor.org/rfc/rfc1350.html), [PXE/BINL ports](https://learn.microsoft.com/en-us/mem/configmgr/core/plan-design/hierarchy/ports), [NFSv4](https://www.rfc-editor.org/rfc/rfc7530.html), [iSCSI](https://www.rfc-editor.org/rfc/rfc7143.html) and [IANA NVMe ports](https://www.iana.org/assignments/service-names-port-numbers?search=nvme).

### 12.2 Firmware selection and trust handoff

1. Parse the client architecture list as 16-bit network-order values. For the initial profiles, use the [IANA architecture registry](https://www.iana.org/assignments/dhcpv6-parameters/dhcpv6-parameters.xhtml) assigning `0x0007` to x64 UEFI, `0x000b` to ARM64 UEFI, `0x0010` to x64 UEFI HTTP and `0x0013` to ARM64 UEFI HTTP. The older RFC 4578 table differs for values 7 and 9. IANA lists 9 as EBC. Allow verified firmware-specific overrides as explicit inventory exceptions. Reject unsupported combinations.
2. For firmware PXE, select the signed shim and its paired EFI executable for the architecture. For HTTP Boot, return the qualified EFI URI. For an already chainloaded iPXE client, recognize its user class and return a boot policy or boot script, avoiding another copy of iPXE. Keep a bounded retry count and recovery path. See [iPXE DHCP logic](https://ipxe.org/howto/dhcpd) and [chainloading](https://ipxe.org/howto/chainloading).
3. Preserve firmware trust through EFI loader, kernel, command line, initrd and root identity. For Linux the simplest deployment is a signed [Unified Kernel Image](https://systemd.io/ROOTFS_DISCOVERY/) containing the approved kernel, early userspace and command line. When using separate files, authenticate every mutation-relevant input. An EFI executable signature alone says nothing about a fetched script, response file or independent WIM. Keep all install permissions in a separate authenticated exchange by the running agent.
4. Test the **actual iPXE binary** for HTTPS, trust roots and necessary image verification facilities. [iPXE crypto](https://ipxe.org/crypto) describes build-time features, while [Secure Boot builds](https://ipxe.org/secboot) have a constrained feature set. If the binary cannot enforce the chosen policy, hand off to an approved signed EFI bootstrap that can verify it. Keep long-lived keys off DHCP, TFTP, boot arguments and HTTP URLs.
5. For an authorized BMC, read the [Redfish ComputerSystem](https://redfish.dmtf.org/schemas/DSP0268_2026.1.html) resource and supported boot overrides. Record its prior values and revision. Set `BootSourceOverrideEnabled=Once` with supported `Pxe` or `UefiHttp` target, verify the echo, and invoke the separately approved restart. After boot, verify the override cleared. Reconcile a timeout by rereading the BMC and host boot ID before any retry. For persistent diskless use, configure an explicit network-first boot policy whose default action can only mount the assigned runtime or enter rescue. Permanent install is always a separate expiring job.

### 12.3 Durable records, jobs and API

Use the existing orchestration journal and extend its typed payloads. The following logical keys also define the required uniqueness constraints if a relational backend is used.

| Record | Unique identity | Required fields and conditions |
|---|---|---|
| Host | tenant + physical host ID | Expected key, observed boot ID, inventory digest, NIC, accepted profile revision, active job. One outstanding destructive operation per physical host. |
| Release | immutable manifest digest | Target arch, boot method, minimum firmware, loader/kernel/initrd/root identities, ordered chunks, total length, provider, expiry and policy floor. |
| Job | tenant + request ID | Intent digest, expected inventory version, profile digest, approval record, exact action, deadline, state revision and last receipt. Repeating an ID with different intent returns conflict. |
| Boot attempt | job ID + attempt sequence | Boot ID, proof challenge, trusted key identity, creation and expiry times, consumed state, prior boot entry. |
| Volume lease | volume ID + fencing epoch | Host identity, initiator ID, session binding, target observation, expiry, last flush, release or fence proof. Unique active writer per writable volume. |
| Effect | job ID + step ID | Input digest, pending/confirmed/unknown, issuer, observation digest, output receipt, observed generation. |
| Progress | job ID + monotonic sequence | Phase, bytes completed, total bytes, retry count, safe cancel flag, error code and bounded redacted diagnostics. |

Proposed HTTP routes share the Plan 1 authenticated web gateway and canonical SDN decoder. An approved local CLI can use the same handlers via IPC. `GET /boot/v1/objects/{digest}` is the immutable data path on the restricted content service. Keep administrative operations on a separate origin.

| Request | Contract | Repeat or recovery |
|---|---|---|
| `POST /v1/provision/plans` | Read inventory, compare desired state, pin release, show exact target and irreversible effects. Return plan digest, risk class and expiry. | No DHCP, storage, boot or power mutation. |
| `POST /v1/provision/jobs` | Supply plan digest, approval reference and idempotency key. Transactionally reserve the host and write an outbox record. | Same request returns the existing job. Stale inventory/approval returns conflict and requires a fresh plan. |
| `POST /v1/provision/attempts/claim` | Authenticated provisioning agent proves identity in a challenge exchange. Bind the attempt to the observed boot ID and current key. Return only the profile and capabilities needed by this attempt. | Persist consumption and result together. A lost response may be recovered by the same authenticated boot. Different boot IDs or keys require a new attempt. |
| `POST /v1/provision/jobs/{id}/effects` | Accept an authenticated receipt with sequence, prior revision, action digest and observed facts. | Deduplicate exact receipts. Conflicting receipts enter reconciliation. Advance only after observing the owning provider. |
| `GET /v1/provision/jobs/{id}` and `POST /v1/provision/jobs/{id}/cancel` | Return phase, latest safe checkpoint and required next evidence. Record cancellation intent. | Cancel before mutation or wait for a safe boundary. A pending device operation must finish or be reconciled. |

**Failure protocol.** Write and sync the intent before contacting an external owner. Dispatch with a stable effect ID, then persist an authenticated observation. On restart, inspect the native target before acting again. A pending GPT write requires reading both partition tables and verifying their device and planned GUIDs. A pending BMC restart requires checking the boot ID and power state. A pending LUN allocation requires comparing the target export with its volume binding. If no observation can establish the outcome, freeze further mutation with `UNKNOWN_EFFECT`. A signed receipt from the web gateway alone cannot prove that the target changed.

## 13. Linux reference implementation for diskless and cache-only SSD clients

### 13.1 Exactly where each byte lives

| Object | Zero local storage | Cache-only SSD | Durable owner |
|---|---|---|---|
| EFI loader, kernel and bootstrap runtime | Download into RAM | Download into RAM | Boot service, signed release |
| Compressed immutable OS image | Demand-read into bounded RAM or whole image if memory permits | Identical reads with a local verified chunk cache | SSD image service |
| OS overlay | Bounded tmpfs, fresh each boot | Same bounded tmpfs | Disposable, except explicitly mapped persistent paths |
| User documents, service state and durable logs | Per-host remote filesystem or private volume | Same remote state | Storage service and its backup policy |
| Machine identity | TPM or authenticated per-host record | Same identity path | Controller and host credential owner |
| Swap, crash dumps, credentials | Disabled or separately qualified | Never written to the disposable cache partition | Dedicated policy where required |

Draw a hard boundary at the cache. A cache-only machine must still boot from a cold server after losing **every byte** on its SSD. If users need offline writable work, select local installation or a separately designed replica system. A writable local replica has different conflict and durability rules.

### 13.2 Boot image pipeline

1. Produce an AOT, versioned, read-only [SquashFS](https://docs.kernel.org/filesystems/squashfs.html) base from a clean target filesystem. Clear unique host IDs, old enrollment files, keys and machine-specific network configuration. Record kernel and module ABI, directory policy and compatible state-schema range.
2. Create a read-only [dm-verity](https://docs.kernel.org/admin-guide/device-mapper/verity.html) hash tree over the image, recording block sizes, data block count, salt, root hash and hash offset. For an appended tree, align and pad the data region and keep the tree outside the mapped data extent. Sign the root hash through the admitted release manifest. A hash root recovered solely from the same mutable disk would provide no independent trust.
3. Split the combined immutable data and hash-tree object into independently addressable chunks. Bind ordered chunk digests, length, geometry and whole-object identity to the signed manifest. Keep the exact manifest and any prefetch index in a verified bootstrap path. Publish only after rereading the stored object and mounting it read-only in a separate fixture.
4. **First pilot** downloads a complete small root into RAM and mounts a verified loop device. **Scalable variant** attaches a read-only Linux [NBD](https://docs.kernel.org/admin-guide/blockdev/nbd.html) client to a local userspace provider that serves verified HTTP ranges. Keep the local connection inside the guest. Use a supported NBD client/server implementation and expose only the read operation. Network traffic to the image service remains HTTPS. No externally accessible NBD export is required.
5. Place dm-verity above the read-only device. Mount the verified SquashFS image as `lowerdir`. Create `upperdir` and an empty `workdir` on the same bounded tmpfs, then mount [OverlayFS](https://docs.kernel.org/filesystems/overlayfs.html). Use a filesystem that supports the required xattrs and directory entry types for the upper layer. Linux NFS is unsuitable for this upper layer. Mount NFS data separately or attach a private block device with a compatible local filesystem.
6. Mount the host's durable data at explicit locations such as `/home` and `/var/lib/<service>`. Provision host-specific config separately from shared files. System units needing a remote dataset must depend on the actual mount and the expected volume ID. If the mount fails, keep the affected service stopped so it cannot write into an empty RAM directory.
7. Move the runtime mounts into the new root and hand off to the real init system. Keep the block reader, trusted certificates, DNS/network dependencies and cache metadata runtime in independent early userspace across the root switch. Pin enough memory for the reader and I/O queues to avoid a page fault that depends on the reader itself. If networking transfers from initramfs to the regular OS, preserve the active route and lease. Test link renewal while reading the root device.
8. On orderly shutdown, stop applications, flush persistent state, release mounts and storage sessions, then tear down overlay, verified device, reader and network in dependency order. On unexpected shutdown discard RAM changes. Recover durable data through the filesystem and storage provider.

```text
UEFI → signed boot bundle → early network + agent
                           ├─ HTTPS image reader ← optional disposable SSD
                           │    ↓ local read-only NBD / RAM-backed loop
                           │    ↓ dm-verity → SquashFS lower
                           ├─ tmpfs upper and work → OverlayFS root
                           └─ private remote data → /home and selected /var/lib/*
                                                    ↓
                                            normal init → SPM and services
```

For a simpler early deployment use a protected read-only [NFS root](https://docs.kernel.org/admin-guide/nfs/nfsroot.html) or an initramfs-mounted NFS export. Direct kernel root needs built-in networking, NIC and NFS support and appropriate `root=/dev/nfs`, `nfsroot=` and `ip=` settings. Document that path's distinct trust guarantees. An NFS directory does not acquire dm-verity checks from an unrelated signed image. For protected deployments require the verified image path or an independently qualified integrity and authentication design.

### 13.3 HTTP reader and cache algorithm

For v1, choose 1 MiB chunks initially, 4 KiB logical blocks, a bounded queue of eight active downloads and one in-flight request per chunk. Evaluate 256 KiB and 4 MiB alternatives from real boot traces. A 32 GiB object at 1 MiB has 32,768 chunks. At 32 digest bytes per chunk the raw digest vector occupies 1 MiB, before encoding and metadata. A flat vector is practical here. For larger images page the vector and authenticate each index page against a signed root. Apply the ecosystem's approved algorithm and tag to every actual digest, with lengths computed from the selected format.

```text
read(offset, count, pinnedManifest):
    reject negative values, overflow, or count > objectLength - offset
    if count == 0 return empty
    for each overlapping chunk in logical order:
        expected = manifest.checkedEntry(chunk)
        content = verifiedRAM.lookup(expected)
        if absent:
            join one in-flight load for this identity or start a bounded load
            try cache record with exact domain, digest, length and format
            on cache miss or verification failure fetch the exact immutable range
            require the expected length and digest before publishing to readers
            optionally queue clean bytes for a disposable SSD cache fill
        copy only the requested slice of that verified buffer
    return the exact requested length or a typed I/O error
```

- For index `i`, start at `i × chunkSize`. End at `min(objectLength, (i+1) × chunkSize) − 1` inclusive. Require checked arithmetic. Request one byte range with `Accept-Encoding: identity` and a strong ETag validator if the origin supports it. RFC 9110 permits a full response to a range request. For this bounded reader accept only a `206` with exact `Content-Range`, total length, expected identity and exact bytes. Abort an unexpected `200` before buffering it. For `412` or `416` stop and revalidate the pinned deployment, preserving the active generation. Never splice two releases. On an origin without range support use individual chunk objects or a bounded whole-image staging job. See [HTTP range semantics](https://www.rfc-editor.org/rfc/rfc9110.html#section-14) and [If-Range](https://www.rfc-editor.org/rfc/rfc9110.html#section-13.1.5).
- On an SSD miss, return verified bytes from RAM to the caller without waiting for cache insertion. Place fills under a temporary object ID, persist data, publish via atomic rename, then commit the index record. On reboot remove incomplete temporary objects and rebuild or validate the index lazily. A cache record is a hint until verified. An SSD checksum failure quarantines that entry and triggers an origin fetch. A bad origin response cannot overwrite a valid cached item.
- Include the trust domain, encryption scope, algorithm, digest, exact length and layout format in the cache key. The signed manifest maps logical offsets to those keys. Reuse a matching chunk across releases only when permitted by both policies. Do not cache per-host secrets or writable state. A revoked image becomes ineligible for boot even if all its chunks remain present.
- Bound active reads, duplicate waiters, pending prefetch and total buffer bytes separately. Prioritize foreground reads. Begin eviction at 85% of the assigned cache quota and stop at 70%, as tuning defaults. Skip pinned in-flight records. When full or degraded, bypass the SSD. A missing cache disk never triggers automatic formatting of a replacement.
- Treat SATA/NVMe health degradation as a signal to stop fills and reduce write amplification. Count logical read bytes, unique verified bytes, origin bytes, speculative bytes and physical cache writes independently. If a 4 KiB request pulls one 1 MiB chunk that is never reused, read amplification is 256×. Adjust chunk size and prefetch using traces from each OS image.
- Keep one signed image generation pinned for the lifetime of the mounted root. Publish a new generation beside it and switch only on a new boot. A failed release reverts to an admitted compatible base plus a compatible state snapshot. For schema-changing state, validate the downgrade path or restore a proven backup before resuming service. A previous boot entry cannot undo a data migration.

## 14. SSD server, writable volumes and fencing

### 14.1 Target-side design

Keep the server OS volume, immutable content space, private writable pool and backup destination separately identifiable. Physical separation is an operational choice. Use the current Linux storage stack for the first pilot. Integrate the selected target through a typed provider and read its actual configuration back after each change.

| Step | Provider action | Evidence |
|---|---|---|
| Create base | Verify the sealed disk image and publish a read-only snapshot with a stable ID. Keep its parent while any clones depend on it. | Origin digest, byte and sector counts, immutable snapshot reference |
| Allocate host | Create a private thin clone or private data volume with an allocation quota and reserved metadata capacity. Preserve existing host state on retry. | Pool UUID, private volume UUID, parent and capacity |
| Export | Bind the volume through a stable target name and LUN. On Linux use an explicit [LIO backstore, portal, ACL and mapped LUN](https://docs.redhat.com/en/documentation/red_hat_enterprise_linux/8/html/managing_storage_devices/configuring-an-iscsi-target_managing-storage-devices). Require authenticated initiators, access policy and protected transport. | Target identity, portal, mapping, expected initiator and current epoch |
| Attach | Observe the client-side device WWID, sector size, capacity and allowed paths. Confirm the host sees only its own writable storage. | Session ID, target mapping and actual device identity |
| Snapshot | Request an application checkpoint, flush and freeze through the native provider, take snapshot, thaw even on failure. Label crash-consistent snapshots accurately. | Snapshot ID, consistency level, independent restore readback |
| Detach | Stop users, unmount, flush, close sessions, revoke mapping, verify target-side absence. Preserve volume by default. | No active paths or mappings, retained-data receipt |
| Retire | Check all clones, backup retention and restore policy. Delete only under an independent approved data-retirement job. | Destruction authorization, affected identities and observed result |

For **SAN root boot**, an appropriately configured [iPXE sanboot](https://ipxe.org/cmd/sanboot) path can describe an iSCSI disk via iBFT. Qualify the boot firmware, storage target and operating system together. Keep the NIC, network route, initiator, root filesystem and multipath drivers available before the root mounts. On dracut-based Linux, verify the selected release's [firmware and iBFT options](https://manpages.debian.org/unstable/dracut-core/dracut.cmdline.7.en.html) and identify the actual root partition. Measure the transition from firmware session to OS-owned storage. Do not pass reusable secrets in a SAN URI. An initiator IQN is a name and can be duplicated. Enforce authentication and target-side access controls. If a platform cannot keep the required secrets confidential or preserve the boot session, select a signed RAM environment or a permanent local install.

For **NVMe/TCP**, first ship a post-boot data-volume provider. Bind subsystem NQN, host NQN and host ID, namespace identity, discovery and I/O endpoints. Confirm NGUID, EUI-64 or UUID, geometry, path state and reservation capability before merging paths. Promote to a root device only after a separate native early-boot provider acquires that namespace before normal userspace. The iSCSI iBFT path does not establish NVMe/TCP boot support.

### 14.2 Single-writer invariants

1. Persist the intended host, volume and next fencing epoch. Keep the new mapping disabled while the previous epoch may still have I/O in flight.
2. Ask the original owner to drain and flush. If unreachable, use a qualified provider's storage-side fencing operation, such as revoking all old sessions and mappings with verified I/O exclusion, or a tested persistent reservation scheme. An expired controller lease alone cannot fence an active block initiator.
3. Verify the old owner cannot write on **any** path and that outstanding writes have settled. Keep the volume unavailable if completion is ambiguous. Never grant the next writer merely because a heartbeat was missed.
4. Atomically advance the ownership record and expose only the new mapping. Confirm actual session, stable ID and generation before opening the filesystem for writes. Retry reads against another path only when device identity and consistency match.
5. On target restart, reconcile actual mappings and unsatisfied fences before accepting new leases. Refuse stale reconnects. For a control-plane outage, define a grace period for existing sessions and suspend reassignment until the storage owner can prove fencing.

An optional **writable block cache** is a separate product mode. Linux [dm-cache](https://docs.kernel.org/admin-guide/device-mapper/cache.html) has metadata, cache and origin devices. Explicitly select and inspect write-through mode for a pilot because default write-back would allow dirty data to exist only on the SSD. Test degraded cache removal, flush and persistence, and rebuild from the origin. Keep this mode out of the disposable image-cache implementation. A PC with a write-back cache holding dirty blocks no longer satisfies the cache-loss invariant.

## 15. Per-OS installer adapters and handoff evidence

Each adapter produces a native installation plan from the same immutable manifest, approved device identity and prior observation. Store the digest of rendered native configuration with the job. Revalidate it inside the provisioning agent. Arbitrary user-supplied shell, answer-file commands and URI substitutions cannot run with provisioning privileges.

### 15.1 Ubuntu and other Linux targets

1. Mirror the admitted distro ISO and the exact kernel/initrd pair from that release. For Ubuntu live-server media, map `/casper/vmlinuz` and `/casper/initrd` to immutable URLs. A generated boot entry supplies the ISO source, DHCP and appropriate autoinstall flags for that release. Validate the boot entry in the real firmware path used by the lab. See [Ubuntu UEFI PXE](https://ubuntu.com/server/docs/install/netboot-arm64/).
2. Generate cloud-init NoCloud `user-data` and `meta-data` under a per-job seed directory. Use the `ds=nocloud;s=https://…/` form with trailing slash and proper quoting for the chosen bootloader. Give the instance a unique identity. Validate the versioned `autoinstall` YAML against the chosen Subiquity schema. Generate native YAML at the adapter boundary using a typed emitter.
3. Match a single live disk by exact stable serial and geometry with an independent preflight. Disallow selection by largest disk, wildcard or discovery order. If the native adapter cannot preserve a unique match, stop before the partition action. Prevent unattended fallback to another disk. Keep the desired source mirror and installer revision pinned for reproducible deployments.
4. Install only the bootstrap agent and public trust configuration before reboot. On first boot verify the root partition, EFI path, OS build, network and host enrollment. Apply the pinned SPM graph, then verify a service request. Save redacted installer logs and the plan digest.
5. A separate RHEL-family provider can emit validated Kickstart input via `inst.ks=` and a compatible repository via `inst.repo=`. Keep its storage and package-group logic separate from Subiquity.

References include [NoCloud](https://docs.cloud-init.io/en/latest/reference/datasources/nocloud.html), [Subiquity storage matching and schema](https://canonical-subiquity.readthedocs-hosted.com/en/latest/reference/autoinstall-reference.html) and [RHEL automated installation](https://docs.redhat.com/en/documentation/red_hat_enterprise_linux/9/html-single/automatically_installing_rhel/index).

### 15.2 Windows via custom WinPE

1. Pin the supported ADK, WinPE add-on, target architecture, selected Windows image edition/index and NIC/storage driver catalog. Compose a custom boot WIM containing the signed provisioner and minimal needed components. Qualify the EFI trust chain and boot-file signing policy on that machine.
2. Boot the approved WIM via a qualified custom PXE provider or [iPXE wimboot](https://ipxe.org/wimboot). Keep the WIM, boot manager, BCD and RAM-disk files consistent for the selected mechanism. Authenticate the WIM and any customization files. Avoid dependence on the installation-media WDS-mode workflow described in [Microsoft's support matrix](https://learn.microsoft.com/en-us/windows/deployment/wds-boot-support).
3. Start `wpeinit`, verify NIC and disk driver availability, obtain a fresh challenge and identify the exact disk through the WinPE provider. Bind the current Windows disk number only after checking the stable ID and size. Use a permitted Setup/unattend flow or a separate checked image-apply flow. For DISM, render the correct UEFI/GPT layout including ESP, MSR, OS and recovery partition where required. Apply the exact WIM index, install boot files with BCDBoot, configure recovery, and inspect the resulting boot configuration before restart.
4. For custom captured reference systems, use Sysprep generalization before duplication. Provision host-unique identity and management credentials after the native setup phases. Validate target edition, expected root device, native service, update and subsequent autonomous reboot. Keep account activation and approval requirements with the organization's deployment process.
5. Keep generic Windows remote-root caching unavailable until there is explicit platform-specific evidence for the exact OS, network boot stack and storage provider. Offer local installation with a server-side SSD image cache meanwhile. Never present a WinPE RAM boot as a diskless Windows desktop.

References include [WinPE startup](https://learn.microsoft.com/en-us/windows-hardware/manufacture/desktop/wpeinit-and-startnetcmd-using-winpe-startup-scripts?view=windows-11), [WIM deployment](https://learn.microsoft.com/en-us/windows-hardware/manufacture/desktop/capture-and-apply-windows-using-a-single-wim?view=windows-11) and [generalization](https://learn.microsoft.com/en-us/windows-hardware/manufacture/desktop/sysprep--generalize--a-windows-installation?view=windows-11).

### 15.3 FreeBSD and other BSDs

For the FreeBSD reference profile, stage the release-matched kernel and loader. Choose `/boot/loader.efi` for supported UEFI PXE, with the legacy `pxeboot` route as a separate BIOS profile. Set the authorized NFS root path for the diskless profile and test the actual loader's RPC/NFS requirements. Keep the base export read-only. Supply per-host configuration and writable directories through diskless startup and explicitly isolated data exports. Qualify UID/GID mapping and export permissions with a second machine.

For permanent installation, run a RAM-backed installer with a generated [bsdinstall script](https://man.freebsd.org/cgi/man.cgi?query=bsdinstall&sektion=8). Bind distribution sets, destination, filesystem choice and the configuration stage to the approved plan. Resolve the current GEOM device from the stable identity before partitioning. Test UFS and ZFS separately, including first boot, `rc.d` service and native package operation. [FreeBSD's PXE handbook](https://docs.freebsd.org/en/books/handbook/advanced-networking/) describes the diskless mechanisms.

Implement [OpenBSD autoinstall](https://man.openbsd.org/autoinstall.8) response-file generation separately. Its DHCP/HTTP discovery must only access a constrained network and data safe for that transport. For high-assurance unattended deployment use an authenticated local stage or keep the job manual. For [NetBSD](https://www.netbsd.org/docs/network/netboot/local.install.html) select the port-specific installer kernel or miniroot and verify the install and reboot paths for that port.

### 15.4 SimpleOS native progression

1. **First usable host installation.** Boot a qualified signed Linux provisioning environment, validate the SimpleOS bootable carrier and root evidence from Section 11, write only the admitted target and read back the exact image length. Restart through the real EFI entry with provisioning media absent. Report the actual root provider, partition identity, kernel build and service health.
2. **Native SimpleOS installer.** Connect verified inventory to F04, add real durable checkpoints and restart handling, persist GPT and filesystem evidence, use byte-safe EFI writes and verify the recovery path. Give the process only the required device grant. Keep signed [SCR2 boot policy](https://github.com/ormastes/simple/blob/1f10ff3c59b4dcbb0fd5941fe78d54b9d6e4821c/src/os/kernel/loader/x86_64_signed_artifact_receipt_boot_policy_v2.spl#L1-L18) and the release image authorization as independent checks.
3. **SSD-less SimpleOS.** Begin with a complete verified memory-backed root. Acquire the NIC and bring up the real stack, authenticate host identity and mount a private state service. Gate diskless capability on sustained networking, remote state durability and a clean no-disk reboot. A RAM-only demonstration without state earns a separate rescue result.
4. **Cache-only SimpleOS.** Implement an immutable read-only `BlockDevice` provider over the verified chunk reader with bounded async queues, page ownership, request cancellation and backpressure. Each outstanding read retains its image generation. Map the actual SimpleOS filesystem above the provider. Store private writes through a separate service or qualified target. Reuse manifest/chunk fixtures across Linux and SimpleOS, while keeping Linux NBD, OverlayFS and dm-verity specific to the Linux adapter.

## 16. Reproducible acceptance lab and sizing

### 16.1 Fixture layout

Use an isolated virtual switch with no physical uplink. A documentation-only example assigns `192.0.2.10` to the provisioning server, `192.0.2.11` to the storage target and a reserved range to test guests. Use a private lab CA and a dedicated test trust store. Reserve fixed test firmware and NIC versions. Capture console output, service logs, traffic counters and target-side observations without credentials. Keep one fresh UEFI variables file per VM and retain it across reboot tests.

| Guest | Hardware fixture | Primary acceptance test |
|---|---|---|
| A | x86-64 UEFI, NIC, zero block devices | Full diskless login and write/read host-private file |
| B | Same family, distinct NIC identity, one disposable cache disk | Boot twice, demonstrate lower origin bytes, destroy cache fixture, repeat without state loss |
| C | Two disposable OS disks with different stable IDs, one decoy | Install only to the selected device, reboot with PXE and installation service absent, verify decoy bytes unchanged |
| D | Private iSCSI LUN and two paths to the same backend | Prove stable device identity, flush and readback, stale-initiator fencing and path failover |
| E | Target-specific Windows, FreeBSD or SimpleOS firmware and driver profile | Boot the target-specific installer, verify native health and repeat independently per OS/version |

### 16.2 Suggested automated procedure

1. Record tool versions, firmware and boot asset digests, inventory, initial disk checksums, image binding and expected host IDs. Preflight the lab interface and assert no DHCP advertisements outside the lab.
2. Boot A and B concurrently. Verify distinct DHCP identities and challenge responses. Write distinct random markers to identical private paths. The base digest remains unchanged and neither guest can read the other's marker.
3. Restart A and B. Check that transient root changes disappeared, both expected private markers survived, subscriptions to mounted datasets are correct and application health checks pass. Confirm the object server saw fewer transferred image bytes for B under the same workload.
4. Inject one fault per run into disposable fixtures. Change a cached chunk, stop the cache writer mid-publish, remove the cache device, revoke an image, change the origin's validator, return an incorrect range, exhaust the cache, interrupt the controller and disconnect private storage. Expect verified refetch or a classified stop, zero cross-generation reads, zero stale writer grants and no reset of private data.
5. Run C with reordered device enumeration, then a replacement device between plan and commit. Expect refusal on mismatched identity. Retry with an independently admitted test plan. Reboot and verify OS identity and installed service behavior. Restart after each checkpoint and compare actual storage contents with the recovered journal state.
6. Run D with a lost reply after an acknowledged target flush. Confirm absence of duplicate application writes. Leave the previous initiator connected while requesting reassignment. Reject reassignment until storage-side fencing succeeds. Restore a private snapshot to an isolated new volume and verify file-level contents.
7. Repeat E for each supported adapter. Independently record successful firmware boot, completed disk installation, first-boot enrollment and SPM application deployment. An early pass cannot advance a later stage.
8. Export the evidence, drain services, detach mappings and retire only disposable lab assets. Compare final host networking against the initial state. Package tests for NB-02, NB-03/04, NB-05, NB-06 and NB-07 separately so a SAN failure does not obscure local-install results.

### 16.3 Which cache changes network demand?

The server SSD cache reduces upstream downloads and server storage latency. Every payload byte still crosses the server's client-facing network unless the PC has a local hit. For a simultaneous boot batch, let `N` be clients, `B` mandatory bootstrap bytes per client, `W` the image bytes demanded per cold client after read amplification, `h` the fraction of those bytes served from each PC's verified cache, and `R` the shared link bit rate. The ideal lower bound for transfer time is `8 × N × (B + W × (1 − h)) / R` seconds, excluding control traffic and retries.

| Illustrative batch | Link | Bytes delivered across client-facing link | Ideal transfer floor |
|---|---|---:|---:|
| 10 PCs, 8 MiB bootstrap + 480 MiB image working set, cold | 1 Gb/s | 4,880 MiB | 40.94 s |
| Same batch with server SSD cache only | 1 Gb/s | 4,880 MiB | 40.94 s |
| Same batch with 90% byte hits on each PC | 1 Gb/s | 560 MiB | 4.70 s |
| Same cold batch | 10 Gb/s | 4,880 MiB | 4.09 s |

These examples use hypothetical working sets. Record actual bootstrap, requested, verified, served, duplicate and prefetched bytes. Separately measure p50/p95 boot-to-agent, first application request, queue wait, CPU, peak RSS, remote volume latency, server and client physical SSD writes, error recovery duration, and achieved throughput. Run cold and warm cohorts with 1, 2 and 10 clients, keeping image, target, concurrency and workload constant. Capture at least 30 boot observations per reported cohort for exploratory p95 and publish the sample count. Do not turn the ideal network floor into a service-level promise.

## 17. Release conditions and operator diagnosis

| Symptom | First evidence to inspect | Safe next action |
|---|---|---|
| Firmware receives an address then loops | Offer architecture, iPXE user class, boot filename and chain counter | Correct the first-stage versus second-stage map and test a discovery-only profile |
| EFI launches but root does not mount | PCI/NIC ownership, module ABI, routes, certificate time, image digest, block geometry and iBFT path as applicable | Enter RAM recovery, retain the failed manifest and device observation |
| First boot immediately starts installation again | Firmware override, boot policy generation, consumed attempt and disk entry | Revoke the transient install policy and verify the intended runtime boot path |
| Warm boot transfers as many bytes as cold | Cache role, local hits by bytes, object validator stability, prefetch waste and selected cache partition | Confirm a local cache exists. Trace digest misses before changing capacity |
| Host-private data appears empty | Actual mount source, volume ID, lease, UID mapping and service dependencies | Stop writers, check the assigned volume and reconnect or restore with ownership checks |
| SAN ownership or write outcome is ambiguous | Target session list, all mapped paths, persistent reservations, last flush and journal | Preserve evidence, keep the volume fenced and reconcile the previous writer before activation |

Promote each tuple independently by provisioning server OS, target OS and build, architecture, firmware, NIC, Secure Boot mode, storage backend, boot mode and cache policy. Publish the verified tuple with the requested capabilities, observed failures and next unsupported feature. Recheck mutable provider requirements when firmware, installer media, OS versions or signing roots change. The design supplies an implementation baseline and test protocol without requiring the developer to rediscover the boot and storage architecture.
