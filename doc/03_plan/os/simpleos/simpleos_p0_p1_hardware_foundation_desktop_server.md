# SimpleOS P0–P1 | Hardware foundation, desktop and server

**Architecture, interface design and implementation plan** · 20 December 2026 · Proposed for SimpleOS maintainers  
**Companion** · [P2–P3 advanced desktop and server](./simpleos_p2_p3_advanced_desktop_server.md)

## 1. Release decision

Build one hardware-oriented exokernel with a common Simple SDK, user-space drivers and selectable library OS policies. Ship a small recovery environment, a desktop profile and a headless server profile from the same tested artifacts. A developer profile can add the compiler, SCV, Caret Suite, Spy and T32 to either installation. A headless install must boot without a compositor or a compiler.

**P0 delivers a usable installation on a named machine.** A user can install, log in, use files and networking, update and recover. A desktop user can interact with a real browser. A remote administrator can manage a persistent service and restore its data. Every hardware claim names a board or VM, device, firmware and backend.

**P1 targets daily use on a declared support matrix.** Add laptop and peripheral support, Korean input, accessible workflows, productivity tools and routine server roles. Each package can ship on the targets it passes. An unsupported radio blocks that radio claim and the corresponding laptop profile, without holding up a wired server.

P0–P3 refer to product priorities. Compiler stages and GitHub issue severities are separate. Work IDs such as `F01`, proposed operations and performance targets describe planned work. Existing source symbols are identified in context.

| Start here | Implementation detail |
|---|---|
| Platform and driver owners | [Resource boundaries](#3-resource-boundaries) · [Driver design](#4-common-driver-design) |
| Framework and application owners | [Plugin admission](#5-plugin-and-package-design) · [Shared interaction model](#6-one-interaction-model) |
| Product teams | [P0 work](#8-p0-implementation-plan) · [P1 work](#9-p1-implementation-plan) |
| Release and verification | [Host matrix](#7-native-and-hosted-execution) · [Tests and release gates](#10-qualification-and-handoff) |

## 2. Evidence and ownership

This is a source review against [SimpleOS 1044112a](https://github.com/ormastes/simple-os/tree/1044112a16ccfd406ddfa7453b989127613bb885), [Simple release/1.0.0 6d7c3864](https://github.com/ormastes/simple/tree/6d7c386439aaebfbb3fb645eeabaab2fedb0810e) and [Caret Suite bc784906](https://github.com/ormastes/simple-caret-suite/tree/bc784906d2be82a977716754199e5de710aa0f8). The README describes a capability microkernel. The [storage and device design](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/doc/04_architecture/os/simpleos/kernel/simpleos_exokernel_storage_architecture.md) specifies the hardware-oriented exokernel direction used here. Preserve the existing IPC, scheduler and capability primitives as that design is implemented.

| Existing evidence | Consequence for this plan |
|---|---|
| [Live OVMF WM boot evidence](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/README.md) and [December qualification report](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/doc/09_report/os/simpleos_completion_qualification_report_2026-12-14.md) cover different runs. The earlier report left live browser, accelerated graphics and physical interaction work open. | Rerun each path at the selected revision. Preserve the successful VM boot as a regression scenario. A captured frame establishes only what it shows. |
| [Settings](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/apps/settings/settings_app.spl) changes local labels and status. [Network Monitor](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/apps/network_monitor/network_monitor.spl) contains sample interface data. | Connect both to typed queries and readback before reporting a device change. Keep fixtures in preview and test builds. |
| [ClipboardService](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/common/ui/clipboard_service.spl) already has bounded history and a host bridge. [NVFS extensions](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/nvfs/driver/extensions.spl) still return Unsupported for multiple operations despite existing core code. | Revise the earlier gap inventory. Integrate clipboard across sessions with explicit policy. Test NVFS through its public driver calls, including durable effects. |
| [Init](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/init/init_service.spl), [SFTP](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/apps/sshd/ssh_sftp_v3.spl), [A/B update logic](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/update/transactional_rollback.spl) and [container provider](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/container/runtime_provider_v1.spl) exist. | Require actual start, restart, reconnect and recovery. The container adapter documents a single attempt. Persistent reconciliation remains a separate deliverable. |

**Source ownership.** Use the [SimpleOS tracking policy](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/doc/08_tracking/README.md). Record each OS work item in `ormastes/simple-os` with its acceptance scenario and evidence link. Leave compiler target, compiler regressions, common ABI and still-required cross-repository gates with `ormastes/simple`. Link both issues when an ABI change spans repositories. Keep existing release checks until a clean independent build passes equivalent tests. The [orchestrator migration notice](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/app/orchestrator/README.md) points new product work to Caret Suite.

At intake, classify each **operation × target** as source found, model only, partial, verified live, blocked, unsupported by design, or implementation needed after search. Search the SDK, satellite repositories, installed package manifest and tests before starting new code. Preserve the distinction between an unverified host port and a missing implementation.

## 3. Resource boundaries

```text
 GUI / TUI / CLI / optional web administrator / automation
                ↓  CID binding, request, current revision
 Simple App Interface → user-space domain service or chosen LibOS
                ↓  SOSIX typed operations, completion and event streams
   ┌────────────┴──────────────────────────────────────────────┐
   │ Control: bus manager → supervisor → live device registry  │
   │ Data:    granted session → bounded queues → driver task   │
   └────────────┬──────────────────────────────────────────────┘
                ↓  authorized buffers, interrupts and mappings
 SimpleOS protection primitives → hardware or virtual device
 Alternate host build → SOSIX host provider → host OS API
```

The kernel tracks ownership of CPU time, address spaces, frames, IPC credentials, interrupt delivery, device mappings and DMA isolation. It enforces limits and revocation. Bus enumeration, device policy, filesystems, TCP, desktop policy, packaging and server roles stay in user space. The driver owns device programming. A service or LibOS chooses scheduling and buffering policies within its grant. Native applications may choose a bounded queue for high-throughput I/O when admitted. Ordinary applications receive mount, stream, socket, surface or service handles. POSIX descriptors and paths project those handles.

Keep kernel and device code MDSOC-only. Use MDSOC+ for service and application composition. An interrupt or completion path cannot depend on UI types, SDN parsing, plugin discovery, blocking POSIX calls, a GC pause or allocation after activation. Isolate unavoidable platform calls in audited HAL or SOSIX providers. Use Simple for shared logic, SSpec and tooling.

| Owner | Reuse | Add in this work |
|---|---|---|
| Simple SDK | `src/lib/common/contracts/sosix/`, `common/plugin/`, `common/app_interface/`, `common/structural/cid_*`, `nogc_sync_mut/driver/` | Shared types, typed class extensions, compatibility fixtures and portable UI bindings. Publish a pinned SDK before downstream adoption. |
| SimpleOS kernel | `kernel/types/{capability_types,device_mem_types}.spl`, per-architecture HAL and IPC | Validate live owner, object, range, rights and generation at the protection boundary. Keep mechanism changes small and independently testable. |
| SimpleOS device services | `services/pcimgr/`, `services/driver_supervisor/`, `services/device_registry/`, `lib/driver_runtime/` | Common binding lifecycle, instance-aware discovery, resource limits, isolation and crash recovery. |
| SimpleOS services and apps | `services/{init,vfs,netstack,wm,pkg,launcher,update}/`, `apps/`, `tools/` | Durable service state, portable clients, headless administration and integrated package activation. |
| Products | Simple Browser, Office, Caret Suite, Orchestrator, developer tools and service packages | Publish target-specific artifacts through SPM. Keep host UI libraries and the compiler out of the base image dependency closure. |

This split follows the [MIT exokernel resource model](https://pdos.lcs.mit.edu/archive/exo/). Treat [device isolation groups](https://docs.kernel.org/driver-api/vfio.html) and [DMA ownership and synchronization](https://docs.kernel.org/core-api/dma-api-howto.html) as design references. Linux APIs remain behind the Linux adapter.

## 4. Common driver design

### 4.1 Preserve the existing lifecycle

Keep [`std.driver.Driver`](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/nogc_sync_mut/driver/core.spl) synchronous for `manifest_abi_rev`, `init`, reversible `probe`, `attach`, `suspend`, `resume`, `detach` and the compatibility `ioctl`. Execute slow lifecycle work in a supervised control task. The async module re-exports the lifecycle. Add asynchronous class-specific interfaces for actual traffic.

Keep [the DRVS manifest](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/nogc_sync_mut/driver/manifest.spl) at ABI revision 1 for existing drivers. Map its class explicitly into the OS registry. For example, use `Block → CLASS_BLOCK`, `Net → CLASS_NET`, `Gpu → CLASS_GPU` and `Char + serial subtype → CLASS_SERIAL`. Do not cast enum ordinals. Allocate new stable class IDs through the registry schema with an unknown-class error. Retain existing IPC method numbers 1–4.

| Registry or record | Scope and change |
|---|---|
| SDK `DriverRegistry` and `DriverOps` | Local implementations and function dispatch. Keep pointers and opaque contexts inside their owning process. Static builds and admitted modules implement the same class tests. |
| [OS device registry](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/device_registry/registry.spl) | Current same-class registration can replace an existing entry. Index by class and instance, with boot identity and attachment generation. Add paged enumeration, select, watch, remove and resync. Legacy lookup returns a configured default or a deterministic selection with the selected ID visible. |
| [ManagedDeviceGrantBroker](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/driver_supervisor/device_grant_policy.spl) | Preserve exact PCI function, BAR, DMA bound and nonzero IOMMU domain checks. Reconcile the older grant accounting in `grant_broker.spl`. The managed table has four slots and the live registry has 64. Reserve capacity atomically before launch, return explicit exhaustion, release on every exit and size pools per profile. |
| Identity and hotplug | Stable descriptor plus bus path distinguishes devices. A boot-local instance and monotonic generation distinguish attachments. Treat missing or duplicated durable IDs as ambiguous for destructive operations. Never reuse a saved path as proof of identity. |

### 4.2 Separate CPU, bus and device concerns

Give each device implementation four explicit inputs. Architecture code supplies memory ordering, timer and interrupt operations. The bus provider supplies descriptors, resources and hotplug events. The device family supplies protocol logic. The supervisor supplies authenticated grants and quotas. Never select a chipset by CPU architecture alone.

| Layer | Share across targets | Target-specific adapter |
|---|---|---|
| CPU and board | Interrupt registration semantics, deadlines, page and cache requirements | x86-64 ACPI and APIC, ARM64 firmware tables and GIC, RV64 device tree and the selected interrupt controller. Choose per board after discovery. |
| Bus transport | Enumeration, identity, generation, attach and disconnect events | PCI configuration and BARs, VirtIO PCI versus MMIO transport, USB control transfers and endpoint lifetimes |
| Memory and queues | Buffer ownership, descriptor bounds, scatter/gather limits, completion accounting and reset behavior | IOMMU mappings, cache maintenance, ordering barriers, address width and coherency |
| Device family | NVMe commands and completions, NIC packet layout, HID reports, display modes, audio stream states | Register access, queue doorbells, vendor quirks, power transitions and reset sequence |
| Hosted and replay | Class requests, output schema, errors and fixtures | Host handle implementation or recorded events. Replay cannot issue live MMIO, DMA or interrupts. |

**Migration order.** Extract one pure descriptor parser and queue model from each pilot driver. Wrap existing target entry points with the common lifecycle. Compare identical request traces against the old implementation on separate test runs. Switch the class binding one target at a time. Keep a pinned recovery driver until boot, fault and performance tests pass. Never let both drivers concurrently own the same device.

### 4.3 Driver lifecycle and isolation

1. Enumerate through PCI, ACPI, device tree, USB or a virtual bus. Normalize bus-specific identifiers in adapters. `match_driver_name` can supply legacy candidates. Rank using match specificity, target support, explicit administrator pin and a deterministic tie rule. On unresolved conflicts show both candidates and leave the device unbound.
2. Validate package and ABI, reserve resources and start an isolated driver task. Provide read-only discovery data or narrow probe rights. `Reject` releases the reservation. `Defer` records one dependency and a bounded retry condition. `Accept` permits the supervisor to request the final grant.
3. Compile workload policy into `CapGrant` and `SpawnSpec` with [`compile_workload_manifest`](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/workload/workload_manifest.spl). The scheduler installs the capability space. Separate discovery and final binding into distinct task starts if the existing grant API cannot extend a live task. Revalidate the device generation before attach.
4. Bind only the needed MMIO windows, IRQs and DMA buffers. Verify isolation for the entire device group before granting direct access. Where isolation cannot be established, keep device programming in a trusted broker with bounded copies or refuse the operation. A bounce buffer alone cannot contain an untrusted bus master.
5. Publish only after `DriverLifecycle`, `DriverEventLoop` and `ServiceEndpoint` report readiness and a class-specific health check succeeds. Expose the actual provider, capabilities, limits and fallback reason.
6. On detach or upgrade stop new work, withdraw the endpoint, quiesce submissions, drain completions with a deadline, disable further device access and interrupt delivery, fence or reset the affected group and invalidate mappings. Reclaim memory **only after** proving DMA has stopped and translation invalidations have completed. If the driver died, the independent supervisor and kernel must do this. Quarantine the device and retain affected pages if proof is unavailable.
7. Revoke old authorities, advance the generation, re-enumerate and republish after a fresh health check. Resume follows the same checks when hardware state may have changed. A failed device cannot trigger unbounded restart loops or take an unrelated device offline.

### 4.4 Typed class and queue interfaces

The following is interface notation. Reuse the SDK types and class traits where they already exist. These names describe the additions to implement.

```text
DeviceRef       = (boot_id, class_id, instance_id, attachment_generation)
Session         = (device_ref, scoped_capability, queue_id, queue_epoch, limits)
Operation       = SosixOperationId(slot, generation)
open            (device_ref, class_iface, requested_rights) -> Result<Session, Error>
submit          (session, typed_request, buffers[], deadline_ns) -> Result<Operation, Error>
cancel          (session, operation) -> CancelDisposition
drain           (session, max_items) -> bounded batch of SosixCompletion
watch_devices   (class_filter, since_revision) -> changes or ResyncRequired
quiesce         (session, deadline_ns) -> QuiesceReceipt
```

Use [SOSIX operation slots](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/common/contracts/sosix/operation_v1.spl) and [completion queues](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/common/contracts/sosix/completion_v1.spl). A single owner advances each hardware completion queue and maps device, queue epoch and command ID to the operation. Allocate submission and completion credit together. A full ring returns `WouldBlock` before transfer of ownership. Preserve a reserved path for recovery. Reject stale completions and retire generations safely before wrap. Out-of-order completion is allowed unless an explicit barrier applies.

A submitted buffer stays pinned until the device releases it. A timeout can finish the caller's wait while hardware still owns a buffer. Track a separate reclamation fence and any unknown write effect. Preserve byte counts on partial I/O. Never replay an ambiguous write through another provider. Publish descriptors with the platform's DMA synchronization and ordering primitives. Test coherent and noncoherent devices independently.

| Class | Typed contract and hardware-specific work | Required first proof |
|---|---|---|
| Block / storage | Reuse `BlockDevice`. Add geometry, bounded read/write, flush, discard and health. Support VirtIO block then NVMe. | Two disks, non-default namespace, protected root, flush and reboot. |
| Network | Negotiate features, MTU and queue depth. Reserve RX/TX buffers, subscribe to link changes, report drops. Use VirtIO-net then a named physical NIC. | Two simultaneous NICs, independent link loss and retry without route leakage. |
| Display / GPU | Separate mode discovery, scanout, render submission, damage, present fence and readback. | CPU framebuffer first, host GPU and guest Vulkan separately. Show the backend actually used. |
| Input / USB | Class events carry device, seat, sequence, key/button edge, time and layout. xHCI owns transfers, HID interprets reports, seat service routes events. | Unplug one keyboard during a chord, release focus and preserve the other device. |
| Audio / sensors / power | Streams use format, period, timestamp and underrun counters. Sensors report units and validity. Power transitions are coordinated transactions. | Switch output under load, handle missing sensors, suspend and resume without stale grants. |
| New classes | Define bus adapter, typed class interface, limits, cancellation, health and conformance scenarios. | A replay provider, a live provider and a refusal case must all use one client. |

**NVMe reference implementation.** Use controller identity plus namespace descriptors and geometry. Reserve QID 0 for admin, 1 for system I/O and 2+ for data as specified by the existing design. If the controller lacks the required queues, decline that profile or qualify a separately declared mediated layout. Validate namespace, extent, arithmetic bounds and DMA ownership on each submitted request. A queue number conveys no authority. Keep partition and filesystem ownership exclusive for writes. Separate directory access through mount capabilities. Replace completion polling against copied queue state in `drivers/nvme/nvme_async.spl` with a queue-owned consumer. Exercise flush, FUA where offered, queue exhaustion, controller reset, lost interrupts and generation change. Recheck persisted identity on reboot before reacquiring any lease.


## 5. Plugin and package design

Use a single compatibility and admission path across P0–P3. SPM resolves packages and pins versions. SPK carries artifacts. The OS package service owns the installed set. The Simple composition catalog identifies available providers. The live registry publishes attached instances. Each has one responsibility. Enabling a package never grants hardware authority by itself.

### 5.1 Compatibility contract

1. Bind the artifact digest, publisher, target triple, minimum OS/SDK, DRVS record if applicable, declared dependencies and rollback compatibility into verified package metadata. Use the [SPK adapter](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/tools/pkg/spk_simpleos_adapter.spl) and the existing update trust policy. Hold the verified bytes or an immutable reference through load. Resolve [issue 28](https://github.com/ormastes/simple-os/issues/28) before allowing affected dynamic paths.
2. Reuse `IfaceId(name, major, minor, abi_digest)`, `HostOfferV1`, `PluginAnswerV1` and [`negotiate`](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/common/plugin/negotiation.spl). Require matching name and major, supported minor, accepted interface digest, approved capabilities and compatible Simple ABI. Scope accepted digests to that interface and version. Require final `Ok` before native execution. `OkAbiDeferred` can describe a planning result only.
3. Use `SimpleProviderQueryV1` and the [SMF native loader](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/smf/kernel_plugin/native_loader.spl) for native discovery. Validate sizes, offsets, alignment, schema, unknown required fields, memory class, trust and concurrency up front. Cache the typed session. No path lookup or manifest decode per I/O. Keep [KPF worker frames](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/smf/kernel_plugin/worker_protocol.spl) for isolated execution. Pass handles and bounded offsets on the wire.
4. Map requested rights through trusted policy, spawn the worker, perform the class probe and bind the actual grant. Record `LoadPlanV1` and `LoadReceiptV1` with target, provider and policy generation. Use the signed package verification record for authenticity. A plan hash is only for correlation.
5. Stage candidate versions alongside the active version. Fence consumers, drain, atomically publish the new generation and keep the predecessor pinned until health checks pass. [KPF recovery](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/nogc_sync_mut/kernel_plugin/recovery_transaction.spl) must refuse automatic rollback after acknowledged writes or unknown effects. Reconcile durable state first. Incompatible format changes require an offline recovery plan.

| Plugin family | Binding | Denied by default |
|---|---|---|
| Boot-critical driver | Pinned artifact in the recovery image with isolated runtime where available. Keep privileged early boot code minimal and transfer ownership explicitly. | Runtime replacement while root I/O depends on it |
| Hotplug driver | DRVS + class contract in a supervised capsule | Unbounded DMA, other devices' registers and ambient host calls |
| Service or filesystem | User-space worker or selected LibOS implementation with typed service handle | Unrestricted filesystem, raw controller or inherited login rights |
| Host adapter | Compile for a named host and select from probed capabilities | Impersonating a native SimpleOS device |
| GUI/TUI extension | Declarative command and view contribution bound to existing authority | Independent privilege checks, direct driver handles or unreviewed executable UI code |

**Reference package exercise.** Package a read-only disk health provider before a mutating driver. Bind the proposed `os.block.health` interface to `storage.health.read`, a device selector, a health record with units and a freshness timestamp. Attach a fixture, a hosted provider and a live NVMe provider. All return a typed result or a precise unsupported reason. Attempt an incompatible upgrade, restore the previous binding and verify that no cursor, handle or cached reading crosses generations. Then enable a second disk concurrently.

### 5.2 Installation and launch

Resolve a pinned dependency graph → verify artifacts offline or online → stage in a separate generation → run compatibility and capacity checks → activate → publish launcher entries and file associations → verify a real launch → commit or recover. Make every step resumable by transaction ID. Keep the last bootable image independent of the registry. An interrupted installation must leave either the old or complete new catalog visible. Preserve user data on removal unless the caller explicitly selects deletion.

Wire `services/pkg/pkg_service.spl` to `services/launcher/launcher_catalog_projection.spl` and `launcher_association_registry.spl`. Replace desktop defaults-only loading with a view of the active catalog plus a small recovery set. Resolve conflicts by explicit user preference per file type, then policy, then a chooser. Test launch, uninstall and an interrupted upgrade from all supported client surfaces.

## 6. One interaction model

### 6.1 Semantic owner and adapters

Use the existing [CID schema](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/common/structural/cid_types_v1.spl) and [Simple interface tool](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/app/interface/main.spl) for each package. A conceptual ID describes what an action does. A handler bound to the domain service owns authorization, validation, persistence and recovery. Widgets, keybindings and CLI aliases are projections.

| Owner | Required content |
|---|---|
| `app.interface.sdn` | Resource, command, query, parameters, units, defaults, constraints, errors, feature and requirement IDs. |
| `cli.interface.sdn` | Existing command aliases, flags, structured output and stable exit mapping. Preserve existing callers. |
| `ui.interface.sdn` | Semantic action, accessible name, role, GUI control, TUI key, focus order and help SSpec. |
| `config.schema.sdn` | Durable fields, scope, validation, secret references, lazy loading, merge and restart behavior. One-shot actions have no config key. |
| `*.authority.sdn` and trusted service | Policy ceiling per operation and release audience, principal and resource checks, redacted audit. Never serialize a live capability into settings. |

Use [`AppInterfaceRuntime`](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/common/app_interface/runtime.spl) with `ResourceDescriptor`, `QueryDescriptor`, `CommandDescriptor` and `CommandOutcome`. Keep observed state in `/view`, edits in `/draft` and presentation state in `/local`. Carry request ID, target, expected data revision, policy revision, surface generation and a scoped idempotency key. Bind to the authenticated caller at the service. On a duplicate request with the same body, return the recorded outcome. Reject mismatched reuse.

Map `Draft → Queued → Sent` to `Acknowledged`, `Rejected` or `Unknown`. Show “applied” after authoritative readback. If a reply is lost, query the existing job and reconcile its effect before allowing another change. A long job exposes progress, last safe cancel point, cancel result and final state. A dropped event cursor requires a fresh snapshot. Mark stale data visibly.

**Build checks.** Run the existing interface tool to scan and validate CID bundles. Join each action to the handler, its SSpec help topic and an executed scenario. Require evidence from a real handler rather than a generated pilot receipt. Make synchronization previewable, reject ambiguous reverse mappings, keep aliases with an expiry, and require a second generation pass to produce identical bytes. Lint new drift in CI. Track each legacy exception with its owner and removal test.

### 6.2 First end-to-end workflow

Implement display scale as the first complete mutating path. The names below are proposed bindings, not installed commands.

| Step | GUI | TUI | CLI and service |
|---|---|---|---|
| Inspect | Settings → Display | Settings list, open Display | `display.scale.get` returns target, scale, allowed values, owner and revision |
| Edit | Slider or value field | Arrows or type percentage | `display.scale.set` with screen ID, percent and expected revision |
| Preview | Temporary change with visible countdown | Same countdown, Enter to retain, Esc to revert | Keep recovery mode available. Expiry or client death reverts the preview. |
| Commit | Apply, then refresh | Confirm, then refresh | Persist through the settings service, read actual mode and reopen after reboot |
| Conflict | Show current and pending values | Display both values and reload action | Return `Conflict` or `DeviceGone` with current revision. Never target a newly attached display silently. |

Use the same list → detail → edit → preview → confirm → result sequence for disks, network profiles, applications and server jobs. Keep destructive choices unselected, display the exact destination and expected impact, and require an explicit confirmation bound to the plan revision. Noninteractive changes supply an approved plan reference. A server network change has an independent revert timer until the administrator reconnects.

### 6.3 Replace partial GUI and TUI behavior

| Starting point under `simple-os/` | Implement once in the owner | GUI and TUI acceptance |
|---|---|---|
| `apps/installer_gui/installer_gui.spl` uses a fixed sample disk | Live inventory, removable media detection, partition plan, destination revalidation and recovery log | Wizard and serial wizard select the same device. Replug before commit cancels the plan. |
| `apps/disk_manager/disk_manager.spl` models disks and verification | Real mounts, capacity, SMART/NVMe health, offline checker status, protected root and busy reasons | Disk tree and text table select the second disk, unmount, observe disappearance and show genuine failure. |
| `apps/network_monitor/network_monitor.spl` shows sample addresses | Live link, route, DHCP, DNS, loss, counter deltas and saved profiles | Dashboard and text detail change after cable loss and reconnect. Distinguish missing from zero. |
| `apps/system_monitor/system_monitor.spl` has local counters and fixed process responses | Process snapshots, start generation, rights, actual CPU/memory and guarded termination | A disposable task exits after confirmation. Deny a critical task and a recycled PID. |
| `apps/package_manager/package_manager.spl` uses a local store model | Package jobs, verified catalog, disk budget, progress and actual installed state | Install in GUI, launch in TUI, reboot, remove via CLI, verify all views converge. |
| `apps/file_manager/file_manager.spl` uses VFS and launcher calls | Page beyond the initial listing, distinguish empty and unreadable, support rename, copy, trash, restore, removable media and associations | Navigate 100+ files and a Unicode name. Cancel a large copy, reopen and check no false success. |
| `desktop/app_manifest.spl`, notification center and screen locker | Per-seat sessions, app discovery, notification actions, focus, idle lock and privacy boundaries | Switch users and verify private notifications, clipboard and window content stay scoped. |
| Init, journal, backup and update tools | Service states, error reason, restart history, filtered log stream, retention, job status, rollback and restoration | One administration view with a TUI available over serial/SSH. Check service recovery from a second client. |

Render via `UISession` and existing GUI/TUI backends. Share action IDs, validation, localization, units, accessibility names and error codes. GUI supports mouse and keyboard. TUI supports 80×24, resize, keyboard-only workflows and ASCII fallback. Use plain line output on a serial terminal without cursor control. Provide semantic equivalents for graphical operations, such as file inspection and export. Document real display-only exceptions with `CidSurfaceExemptionV1` and an owner. No inert buttons or fake success states.

## 7. Native and hosted execution

Compile the same domain code and GUI/TUI clients against SOSIX providers. For each operation advertise `Local`, `Remote`, `ReadOnly` or `Unsupported(reason)` after checking the actual backend. Default to the local target. Display host, OS and target device on every mutating form. Never silently route a failed remote action to the local machine.

| Target | First usable scope | Further qualification |
|---|---|---|
| SimpleOS x86-64 QEMU q35 + UEFI | Real boot image, serial TUI, CPU WM, VirtIO block/network, emulated NVMe, PS/2 then USB | Host GPU offload and guest Vulkan separately. Record TCG versus KVM. |
| Physical x86-64 | Select one documented board with NIC, storage, isolation and serial recovery. Freeze model, firmware and IDs before bring-up. | Validate actual interrupts, DMA, disconnect, reset, power loss on test media and thermal behavior. |
| ARM64 and RV64 | QEMU virt, architecture-specific interrupt and DMA providers, same class tests | Add named boards independently. Track ARM64 durability and network work and RV64 service linkage separately. |
| Linux | First hosted GUI/TUI and service reference. Use host files, sockets, desktop and device APIs through adapters. | Device mutations require specific authority. Use disposable volumes in tests. |
| Windows and macOS | Run portable applications, remote administration and native file, display and input adapters | Verify Windows service and volume behavior and macOS permissions, sleep and display changes independently. |
| FreeBSD | Start with CLI/TUI, remote access, files, networking and scoped hosted services | Add GUI and device features only after backend-specific testing. |

Use [SOSIX host contracts](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/sosix/host/service_contract.spl) and `hosted/hosted_wm.spl`. Keep host-only shell, OS library and display dependencies behind narrow adapters. Enforce this with import checks and a build without host providers. Cross-host administration sends authenticated typed requests to a target service. Device handles, memory addresses and local credentials never cross machines. Scope delegated authority at the destination.


## 8. P0 implementation plan

Use the IDs below for tracking. Each row owns a deliverable, its tests and operator help. Dependencies express the earliest integration point. Work on portable clients and replay tests can start earlier.

| ID and owner | Depends on | Implementation and exit test |
|---|---|---|
| F01 · Release engineering | — | Pin source, compiler stage and SDK, firmware, image builder, inputs and hardware matrix. Build a clean image and an independent hosted client. Capture baseline boot, idle, executable sizes, frame times, RSS, DMA bytes and storage latency. Reproduce a passing test and a deliberate failing control. |
| F02 · SDK and composition | F01 | Wire CID, shared result types, plugin negotiation, authority, provider selection and receipts. Implement disk health as the first read-only screen. Start with hosted, replay and absent-provider scenarios. Close the native case with F03 and the remote case with F06 using the same concept IDs. |
| F03 · Device platform | F02 contracts | Introduce instance-aware registry, grant transactions, lifecycle, resource accounting and queue ownership. Convert VirtIO block and one NIC first. Then NVMe, USB input and display. Disconnect one of two devices during traffic and verify the other continues. |
| F04 · Boot and storage | F03 | Real UEFI installer, GPT validation, FAT32 ESP, writable supported root, boot menu, rescue shell, mount by identity, offline check, structured health and recovery. Use disposable disks. Reboot from the installed target without installation media and recover after interrupted setup. |
| F05 · Identity and service management | F02, F04 | Local user and group lifecycle, first admin, login, lock, logout, per-user home, service principals, credential references and policy checks. Extend init with persistent enable/disable, dependency cycle reporting, readiness, restart limits, quarantine and safe mode. Reboot with two users and one deliberately failing service. |
| F06 · Connectivity | F03, F05 | Wired IPv4/IPv6, DHCP, DNS, saved routes, clock sync, managed trust roots, firewall profiles, SSH and SFTP. Establish trusted time before time-sensitive validation. Ensure the selected interface and access policy survive reboot. Demonstrate an allowed session, a denied principal, a scoped transfer and a recovery console. |
| F07 · Updates and recovery | F04–F06 | Signed package install and removal, offline cache, staged OS updates, boot-attempt accounting, health commit, rollback and backup. Restore files, permissions and a service database to a clean test disk. Restore from independent media even if the system volume is lost. |
| F08 · Observability | F03, F05 | Connect process and device metrics, persistent journal, bounded retention, audit, service health and redacted crash exports to live clients. Integrate optional Spy tracing. Fill the log quota, restart the daemon, preserve boot diagnostics and detect a stalled service. |
| D01 · Desktop | F03–F05, F07 for store, F08 for metrics | Start the compositor and shell as supervised services. Wire keyboard, mouse, focus, resize, window recovery, file manager, terminal, editor, display settings, system monitor, installer and store. Complete §6.3 with an independent observer. |
| D02 · Browser | D01, F06, F07 | Build the actual Simple Browser user executable. Use guest VFS, DNS, TLS, keyboard and mouse. Run controlled and live search, reboot and verify profile persistence. Track each render backend separately under §10. |
| D03 · Laptop connectivity | F03, F05, F06 | Select one supported Wi-Fi chipset. Implement radio state, network selection, credential references, association, DHCP and reconnect. Test wrong credentials, access point loss and wake. Required for a laptop claim. |
| S01 · Headless server | F05–F08 | Start a packaged Simple Web and DB workload under separate service identities. Verify remote status, bounded restart, logs and metrics. Write, flush, kill the service, reboot, query the same row and restore an independent backup. No WM or GUI library may be needed. |

**Durability rule.** For F04 and F07, record the expected durable outcome before each cut. Interrupt the installer and updater at staging, metadata publication, boot selection and first health acknowledgment. Recover deterministically to the previous or committed generation. Keep critical state away from media whose replace and recovery semantics have not passed the cut tests. Recheck [FAT32 issue 14](https://github.com/ormastes/simple-os/issues/14) and [ARM64 block issue 24](https://github.com/ormastes/simple-os/issues/24) per affected target. An atomic in-memory state transition provides no evidence of disk persistence.

**First merge sequence.** Start F01 and the two-disk fixture. Land F02 read-only inspection, F03 registration and revoke tests, then F04 installation. Split F05–F08 between identity, networking, recovery and telemetry owners. Build D01 against the same query fixtures during that work. Merge D02, D03 and S01 independently after their real services exist. Keep one compatibility adapter for each converted legacy caller until both paths pass the same SSpec.

## 9. P1 implementation plan

| ID and owner | Depends on | Work and acceptance |
|---|---|---|
| C11 · Storage and protection | F04, F07 | Add partition resize preview, logical volumes, quotas, incremental backup and scheduled restore drills. Implement the missing NVFS walker in [`nvfs_check.spl`](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/nvfs/tool/nvfs_check.spl). Wire snapshot, scrub and dataset key operations through public extension handles. Validate an offline damaged copy and recovery key use. Qualify full-volume boot encryption separately. |
| C12 · System tools | F05, F07, F08 | Calendar and monotonic timers, missed-run policy, time zones, log rotation and forwarding, certificate renewal, secret store, device health alerts and hardware inventory. Integrate the task daemon where its contract fits. Exercise missed jobs, duplicate prevention, retention and expiry. |
| C13 · Fleet and administration | S01, C12 | Add declarative unattended install, first-boot enrollment and target inventory. Use Caret Suite Orchestrator for deployment and a Simple Web administration view over the same service API. Reapply the same configuration with zero extra mutations. Reject a stale revision and recover a dropped connection. |
| D11 · Desktop services | D01, F05 | Per-seat clipboard history with private-content exclusions, drag/drop, MIME handlers, tray, notifications, global search with permission-aware indexing, shortcuts and session restore. Move a file between applications, lock the session and switch users without leaking data. |
| D12 · Input and accessibility | D01, D11 | Korean Hangul composition first, then additional CJK providers, layouts, locale, fonts, selection, screen reader bridge, contrast, magnification and keyboard-only access. Test composition, cancel, focus change, clipboard and file save of `한글 입력 테스트` in editor, browser and TUI. Respect terminal IME ownership to avoid composing twice. |
| D13 · Laptop and peripherals | D03, F03, D01 | Bluetooth pairing, headset and HID profiles, audio mixing and microphone permission, touchpad gestures, touch, battery, temperature, CPU/GPU power states, lid, sleep and wake. Test audio route changes and 50 suspend cycles on the selected laptop. Claim hibernation only after verified restore from disk. |
| D14 · Display and communication | D01, D12, D13 | Multi-monitor arrangement, hotplug, per-monitor scaling, camera capture, screen selection and consent, recording, remote desktop and basic calling. Disconnect a monitor mid-call and revoke capture. Verify the visible indicator and that outgoing media stops. |
| D15 · Daily applications | D02, F07, D11 | Package editor, document, spreadsheet, slide, PDF, mail, calendar, contacts, messaging, password manager and sync clients. Reuse Simple Office and service APIs where qualified. Round-trip fixtures, verify actual delivery or sync, handle offline conflicts and restore after a reinstall. |
| D16 · Renderer qualification | D01, D02, F03 | Qualify retained CPU, host GPU offload and guest Vulkan paths. Fix device buffer synchronization and theme resolution as needed. Track [issue 18](https://github.com/ormastes/simple-os/issues/18) and [issue 19](https://github.com/ormastes/simple-os/issues/19). Run separate board GPU tests. |
| S11 · Network roles | S01, C12 | Package DNS and DHCP servers, time server, VPN, VLAN, host routes and bridge configuration. Keep roles opt-in. Use an isolated test network for DHCP. Verify lease persistence, resolver answers, time source changes, route rollback and reconnect from an independent client. |
| S12 · Identity and shared services | S01, C11, C12 | Directory integration, Simple SSO, certificate and secret management, file sharing, mail, web proxy and cache. Test a login, group change and revoked account across an application and a file share. Verify permissions and data survive restart. |
| S13 · Containers | S01, C11, C13 | Wire OCI metadata to validated images, policy compilation, resource limits, persistent mounts, virtual network and durable lifecycle. Reconcile after controller loss without a duplicate worker. Demonstrate bounded CPU/memory and no orphan mounts. Advertise only tested OCI operations. |
| S14 · Monitoring | S01, C12 | Export host and service metrics with bounded labels, dashboards, alerts, audit search, optional profiling, watchdogs and retention. Trigger a controlled service outage, verify a single alert and its recovery, then measure idle overhead. |

**P1 package rule.** Add the smallest applicable profile dependency. Desktop display and sensor packages stay optional on servers. Server roles install disabled unless the selected profile explicitly requests them. The base rescue TUI, offline package verifier and local recovery path work during a registry or identity outage. Offline recovery respects the administrator's data-access policy.

## 10. Qualification and handoff

### Test families

| ID | Required test and rejection condition |
|---|---|
| Q01 · Contracts | Run SSpec for schema decode, ABI major/minor/digest, target selection, missing rights, deferred ABI, unknown optional fields and incompatible updates. Reject any package that changes a required action silently. |
| Q02 · Devices | Run duplicate-class, table-full, deferred probe, unplug during I/O, stale completion, out-of-order completion, lost interrupt, cancellation and reset cases. Check live resource counts return to baseline. Replay traces in a hardware-free harness before running on the target. |
| Q03 · Interfaces | For every supported mutation, run from GUI, real PTY TUI and CLI on equivalent seeded states. Compare result code, effect, authorization and reloaded state. Assert `GuiActionResult.used_geometry` for pointer tests, collect a presented frame and use [smux PTY tests](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/nogc_sync_mut/ui_test/tui_pty_driver.spl) for terminal input. Test small windows, keyboard-only access and a disconnected backend. |
| Q04 · Recovery | Use independent boot media and disposable volumes. Verify clean install, two cold boots, service restart, incomplete update, damaged backup refusal and complete restore. Record durable checkpoints and compare contents, permissions and application queries. |
| Q05 · Browser and WM | Run idle, full redraw, drag/resize, typing under load, 100 fullscreen toggles, 1,000 window cycles and reduced motion. Boot the real browser, run controlled HTTPS with a fresh marker, then separately search Google for “QEMU virtual machine” by Enter and “Vulkan graphics API” by mouse. Scroll, follow a result, go back, bookmark and reboot. A consent or external block stays pending. |
| Q06 · Server | From another machine perform login, deployment, query, restart, reconnect, update, failed health check, restore and permission revocation. Repeat without a graphical stack. A local loopback test cannot close the remote case. |
| Q07 · Formal checks | Model device grant uniqueness, revoke-before-reuse, queue credits, restart and A/B activation with TLA+. Prove range arithmetic, rights attenuation and generation rejection in Lean where applicable. Replay counterexamples in SSpec. Record tool versions and actual proof runs separately. |
| Q08 · Portability | Repeat applicable client scenarios on Linux, Windows, macOS and FreeBSD. Remove each optional adapter in turn. The application must remain usable for supported functions and show accurate reasons for the rest. |

**Performance targets, pending measurement.** Retain the earlier x86 WM plan's 1080p interactive C2 target of at least 55 FPS with p95 frame interval at most 20 ms. For 4K C2 and 1080p full redraw C1 use 29 FPS and 33.4 ms. For H1 and V1 interactive at 1080p and 4K use 58 FPS and 16.7 ms. Require p95 input-to-confirmed-present at most 33.4 ms and zero lost discrete input events on the named reference setup. Keep CPU-only desktop qualification independent of the full three-renderer claim. Measure physical input separately from QMP injection.

Record cold boot, package size, idle RSS, peak pinned bytes, jobs per second, per-core CPU, storage/network throughput and p50/p95/p99 latency. Use five paired runs on the same image, backend, hardware, workload and power profile. Report each run, dispersion and raw traces. Investigate any repeatable regression before promotion. Do not average percentiles. Run a one-hour nightly soak and a 24-hour candidate soak. Require zero leaked leases, duplicate terminal results or unexplained growth after warmup. These are proposed gates.

### Release record

For each work ID, link requirement → design → source revision → SSpec → executed receipt → issue. Store source and package digests, firmware, target, actual backend, evidence kind, expected and observed effects, timing, negative controls, sanitized artifacts, result, blocker, owner and retest trigger. Distinguish model, hosted, remote, QEMU and physical evidence. A skipped test is pending. Keep release claims scoped to the passing combination.

| Handoff to P2–P3 | Required P0–P1 outputs |
|---|---|
| Driver and accelerator packages | F02–F03 class conformance suite, capacity ledger, hotplug and revocation receipts, D16 renderer matrix where applicable |
| Professional desktop | D11–D15 semantic actions, file and media fixtures, accessibility, permissions and device support list |
| Enterprise storage | F04, F07 and C11 durable flush, recovery and extension capability results by filesystem |
| Cluster and VM roles | S01 and S11–S14 identity, durable jobs, networking, remote metrics and container recovery, plus C13 deployment receipts |

The next plan can start development against the published contracts. Release each extension only when its actual dependencies pass on its intended target.
