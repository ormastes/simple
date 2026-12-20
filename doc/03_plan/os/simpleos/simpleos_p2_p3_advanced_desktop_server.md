# SimpleOS P2–P3 | Advanced desktop, storage and server roles

**Architecture, interface design and implementation plan** · 20 December 2026 · Proposed for SimpleOS maintainers  
**Foundation** · [P0–P1 hardware, desktop and server plan](./simpleos_p0_p1_hardware_foundation_desktop_server.md)

## 1. Release scope

P2 delivers optional professional desktop tools, hardware integrations and production server roles. P3 adds broader application compatibility, specialized peripherals, distributed storage, native virtualization, migration and fleet operations. Install only the selected role and its dependencies. A printer, cluster or VM package must be removable without changing the normal boot path.

The hardware-oriented exokernel remains the foundation. Keep resource ownership, protection, interrupts, CPU and memory mappings, DMA isolation and revocation in SimpleOS. Keep device programming in authorized driver tasks. Keep policy, media processing, network protocols, storage layouts, cluster membership and orchestration in services and LibOS packages. A privileged primitive needs a concrete hardware requirement and a test showing which isolation property depends on it.

| Reading path | Sections |
|---|---|
| Package and driver authors | [Shared architecture](#2-shared-architecture) and [extension contracts](#3-extension-contracts) |
| Desktop and device teams | [P2 professional tools](#4-p2-professional-desktop-and-devices) and [P3 hardware coverage](#6-p3-desktop-and-hardware-coverage) |
| Storage and server teams | [P2 server roles](#5-p2-server-and-storage-roles) and [P3 infrastructure](#7-p3-distributed-systems-and-virtualization) |
| Release owners | [Host and UI matrix](#8-gui-tui-and-host-support) and [delivery and tests](#9-delivery-and-qualification) |

### Source baseline and open work

This plan uses [SimpleOS](https://github.com/ormastes/simple-os/tree/1044112a16ccfd406ddfa7453b989127613bb885), [Simple SDK and tools](https://github.com/ormastes/simple/tree/6d7c386439aaebfbb3fb645eeabaab2fedb0810e) and [Caret Suite](https://github.com/ormastes/simple-caret-suite/tree/bc784906d2be82a9777716754199e5de710aa0f8) at pinned revisions. Statements about code describe the reviewed sources. Suggested operations, roles, budgets and tests are design proposals.

| Source or contract | What to reuse | Work before claiming support |
|---|---|---|
| [Simple media timeline](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/common/media/timeline.spl), [video player](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/apps/video_player/video_player.spl) | Rational frame timing, reversible edits, shared command history and player UI | Native capture, playback, export, reopen, synchronization and device-loss tests |
| [Board GPU implementations](https://github.com/ormastes/simple-os/tree/1044112a16ccfd406ddfa7453b989127613bb885/drivers/gpu/board_vulkan), [open board issue 34](https://github.com/ormastes/simple-os/issues/34) | Provider enumeration and command/readback tests | Physical GPU evidence per board. A forwarded Venus path needs a host and earns a separate VM claim. |
| [NVFS public extensions](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/nvfs/driver/extensions.spl), [scrub](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/nvfs/core/scrub.spl) and [send](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/nvfs/core/send.spl) | Core scrub and sealed arena transfer code | Verify P1 public snapshots and scrub. Implement bounded dataset streams, remote durable commit and consistent incremental recovery. |
| [ObjectRecordV1](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/common/storage/object_record_v1.spl), [hosted file and mail services](https://github.com/ormastes/simple-caret-suite/blob/bc784906d2be82a9777716754199e5de710aa0f8/src/app/dev_server/files_and_mail_v1.spl) | Versioned identity, multipart progress, quota and access checks | Establish protocol coverage, persistence and target-specific installation. |
| [Common container runtime](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/common/contracts/container/runtime_v1.spl), [OCI metadata adapter](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/container/oci_import.spl), [OS runtime](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/services/container/runtime_provider_v1.spl) | Provider capability flags, identity and one-attempt scheduling | Require persistent recovery, network, volume and resource proofs before cluster placement. |
| [Orchestrator package](https://github.com/ormastes/simple-caret-suite/blob/bc784906d2be82a9777716754199e5de710aa0f8/packages/simple-orchestrator/package.sdn), [controller gateway](https://github.com/ormastes/simple-caret-suite/blob/bc784906d2be82a9777716754199e5de710aa0f8/src/app/orchestrator/controller_gateway_v1.spl) | Caret Suite deployment control and per-target policy. The manifest lists Linux AArch64 as tested. | Port the worker and qualify controller and client separately on each target. |
| [QEMU manager](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/app/vm/qemu_manager.spl) | Host-side VM start, stop and management | Add a native virtualization provider and independent evidence before advertising SimpleOS as a hypervisor. |

## 2. Shared architecture

```text
 Consumer apps                 Administrator clients / automation
      └──────────────┬───────────────────────────────┘
           CID + Simple App Interface + trusted authority
                     ↓ commands, queries, progress
    ┌────────────────┼─────────────────────────────────┐
    │ Desktop        │ Storage          │ Server        │
    │ print, media   │ volume, replica  │ network, VM   │
    │ input, color   │ object, archive  │ fleet, HA     │
    └────────────────┴─────────────────────────────────┘
         Simple service lifecycle + persistent job journal
                     ↓ admitted, versioned interfaces
      LibOS / SOSIX devices and streams / remote target API
            ├─ SimpleOS supervised driver + resource grant
            ├─ Hosted OS adapter + local OS permission
            └─ Test adapter + recorded deterministic events
```

Control requests travel through the service with an authenticated target and policy revision. Bulk data travels through bounded shared buffers or a flow-controlled network stream. For example, an editor issues an export request once, then the decoder, renderer and encoder exchange leased surfaces directly. The UI receives progress and the final output identity. It never relays individual frames through SDN.

### Required inputs from P0–P1

| Dependency | Minimum evidence before activation | Behavior if missing |
|---|---|---|
| F02–F03 SDK, device and plugin interfaces | Version negotiation, grant revocation, multi-instance registry, class tests and actual provider identity | Offer offline inspection or remote operation where supported. Block local hardware mutation. |
| F04–F08 durability, identity, network, update and telemetry | Installed and recoverable image, persistent identities and jobs, bounded storage, remote authorization, audit | Keep extensions disabled. Preserve recovery and rollback tools. |
| D11–D16 desktop services and media | Per-seat isolation, Korean input, accessibility, audio, video, capture consent and renderer evidence as applicable | Enable only supported operations. CPU export can remain available when acceleration is absent. |
| C11–C13 storage, timers and fleet | Named volume identities, confirmed restore, persistent scheduling and idempotent configuration | Refuse failover, destructive migration or fleet-wide rollout that needs an unavailable guarantee. |
| S01, S11–S14 server foundation | Headless boot, persistent workloads, access policy, remote jobs, metrics, container recovery | Allow portable clients and development fixtures. Withhold unsupported server roles. |

Development against fixtures may start in parallel. A package declares its own subset of these dependencies. Keep firmware, board support, filesystem format and application versions independently identifiable.

### Package boundaries

Use existing repositories while their APIs stabilize. Put common interfaces and conformance fixtures in the Simple SDK, OS and device providers in `simple-os`, and orchestrator work in `simple-caret-suite`. Put independently consumable media, storage or server products in their owning packages with pinned SDK and target requirements. Use SPM to resolve dependencies and SPK for installation. Avoid a new SDK dependency on an optional product.

Package names such as `desktop.print`, `media.studio`, `storage.replica`, `server.ha` and `virt.native` below are logical role names. Resolve existing package IDs before allocation. Each role exposes a manifest, capabilities, default-disabled permissions, setup and recovery actions, service dependencies, upgrade strategy, help scenarios, metrics and supported-host matrix. Build and test the smallest role without the rest installed.

## 3. Extension contracts

### 3.1 One plugin model

Use [Simple plugin negotiation](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/common/plugin/negotiation.spl), `SimpleProviderQueryV1`, [SMF/KPF sessions](https://github.com/ormastes/simple-os/blob/1044112a16ccfd406ddfa7453b989127613bb885/smf/kernel_plugin/native_loader.spl) and the existing package verifier. Resolve a signed artifact once, keep its immutable identity through activation, check major, minor, ABI digest, actual ABI, target and capability ceiling, and attach a load receipt. Reject deferred native ABI admission. Bind static and loadable variants to identical behavioral tests.

Reuse the SDK's `Driver` lifecycle and DRVS v1 metadata. The P0 live registry tracks device class, instance, boot and generation. The supervisor issues a scoped grant after policy and isolation checks. A plugin may publish multiple typed interfaces. A printer service may expose queue management and print-job queries while holding only a printer endpoint. A renderer extension may accept frame leases without gaining raw display control.

| Proposed interface family | Minimum operations | Resource or state that stays with its owner |
|---|---|---|
| `print.destination` and `scan.source` | enumerate, capabilities, submit, observe, cancel, reconcile | Spooler owns jobs. Device capsule owns transfers. |
| `media.stream`, `media.codec`, `display.color` | describe, negotiate, lease, submit, drain, release, reset | Buffer pool, color metadata, clock and fences stay with the media service. |
| `device.peripheral` and `device.firmware` | identify, subscribe, validate, stage, apply, readback | Device task controls only the approved instance and update transport. |
| `storage.volume`, `storage.snapshot`, `storage.replica` | geometry, reserve, checkpoint, open stream, resume, verify, commit | Storage authority owns extents, writers, generation and commit records. |
| `network.frontend`, `network.fabric` | plan, validate, stage, publish, observe, drain, revert | Network service owns routes, address leases, firewall and sockets. |
| `cluster.membership` and `cluster.placement` | propose, observe revision, lease, fence, reconcile | Quorum service owns committed metadata. The target enforces writer epochs. |
| `virt.machine` and `virt.migration` | capabilities, reserve, create, pause, checkpoint, transfer, resume, destroy | Native or host provider owns vCPU state, memory, virtual devices and routing. |

Encode typed parameters and versions once. Use bounded fixed-width fields and validated arena offsets at ABI boundaries. Avoid exporting process pointers or provider-private handles. Compatibility wrappers translate old operations or return precise `Unsupported`. A new optional operation advertises an explicit capability. Changing semantics, durability or ownership incompatibly requires a new major interface. Retain the old reader for the supported migration window and test old client/new provider and new client/old provider before withdrawal.

### 3.2 Durable jobs and uncertain effects

Reuse `CommandDeliveryState` for request delivery. Keep job execution in a separate record owned by the target service. The following is a proposed logical schema, with local references substituted for raw capabilities.

```text
JobKey        = (target_id, owner_id, operation_id, request_id)
Precondition  = (resource_id, generation, data_revision, policy_revision)
Execution     = (provider_id, package_digest, attempt, lease_epoch, deadline)
Progress      = (stage, sequence, completed_units, total_if_known, cancel_boundary)
Result        = (effect, output_ref, durable_revision, error_id, recovery_action)
Effect        = none | confirmed | partial | unknown
```

1. Persist the request, normalized argument digest and preconditions before work. Repeated submission of the same key and digest returns its prior job. A mismatched digest is a conflict.
2. Acquire a bounded reservation. Re-evaluate authority and generation at the point of effect. Record progress in monotonic order. On reconnect replay from a cursor or supply a fresh snapshot.
3. Cancellation before the commit boundary releases staged resources. After it, finish reconciliation and offer a separate compensation action if the domain supports one. A late completion must still release its own buffers safely.
4. A lost response leaves a sent request with an unknown outcome. Compare the job journal and external state. Never automatically resend a print job, publish a replacement disk map or start a second VM when prior effects are uncertain.
5. Use shadow-read comparisons and a pinned prior generation for upgrades. Roll back executable bindings only when effects and persisted formats allow it. Otherwise retain the journal, restrict writes and run the documented forward-repair or restore procedure.

### 3.3 Hardware data path

For each class, bind buffer rights, memory domain, direction, alignment, maximum transfer, outstanding credits and release fence. Use SOSIX operation IDs and one completion queue owner. Reserve enough completion credits for every accepted job. Bound pinned bytes per session and per role. Drop previews only where the contract permits it. Print records, storage writes and discrete input edges require explicit delivery or failure.

Require an independently enforceable isolation group, DMA revocation and reset boundary for direct assignment. Without them use a trusted mediated service or decline the feature. During a device change, stop new submissions, quiesce, fence DMA and mappings, revoke the old generation and confirm health before republishing. If safety cannot be established, quarantine the device and retained buffers. Reuse P0 evidence and add the class-specific cases below.

## 4. P2 professional desktop and devices

### Delivery plan

| ID and package | Prerequisites | Implementation and exit test |
|---|---|---|
| D21 · Printing and scanning | F02–F07, D11 | Implement spooler, discovery, printer capability negotiation, PDF preview, network IPP, scan acquisition and queued retries. Add USB after network printing. Print a known page to a real printer, scan it back and account for failed or uncertain jobs after service restart. |
| D22 · Display, color and fonts | D12, D16 | Add output profiles, ICC transforms, font fallback, monitor topology, calibration settings and profile-aware preview. Exercise two displays with mixed scaling and a Korean document. Unplug the primary monitor and recover all windows and dialogs. |
| D23 · Camera, photo and audio | D13–D14, F07 | Extend the image viewer and music player with device selection, camera capture, library import, metadata indexing, nondestructive edits, waveform editing and format export. Verify original preservation, undo, readback and disk-full behavior. |
| D24 · Video editing and encoding | D22, D23 | Build a timeline client over the Simple media model. Add clip import, trim, split, transitions, audio tracks, preview proxies, project recovery and cancellable render jobs. Encode on CPU first, then on independently qualified hardware. Reopen and compare the exported file. |
| D25 · Conferencing and remote sessions | D14, S11, S12 | Add screen/window sharing, audio-device switching, call recovery, remote view and separately consented remote control. Show active capture locally. Verify permission withdrawal, revoked sessions and reconnection without re-enabling input automatically. |
| D26 · Professional applications | D11, D12, D15 | Complete office print/export, shared calendars, mail attachments, offline sync conflict resolution and optional maps with a licensed data provider and bounded cache. Test offline editing on two clients, visible conflict resolution and a recovered previous version. |
| D27 · Firmware and hardware tools | F03, F04, F07, F08, D13 where relevant | Add hardware inventory, SSD alerts, supported firmware package matching, update staging, status and recovery guidance. Require vendor-supported workflows, verified model/revision and power prerequisites. Test interruption only in simulators or recovery-capable lab hardware. |

### Print and scan design

A spooler owns per-user queues, quotas and temporary storage. Renderers receive read-only document handles. Printer workers receive a bounded job stream and one destination. Scan workers write into a staging file and publish the final document after validation and flush. Use [IPP semantics](https://www.rfc-editor.org/rfc/rfc8011.html) for supported network jobs. Persist the remote job ID when returned. Distinguish local acceptance, transfer, printer acceptance and completion.

**Recovery exercise.** Drop the response after printer acceptance. Reconnect using the recorded destination and job identity, ask the printer for its status and show that status on both clients. If the destination cannot confirm whether it printed, require a user decision before any reprint. Test printer unplug, out of paper, canceled scans, private queue visibility and spool exhaustion.

### Media pipeline

```text
 camera / file / screen lease → capture or demux → decode
                → timestamped audio and video buffers
                → effects and composition → preview or encode
                → staged output → flush → reopen → publish
```

Use one media clock and exact rational frame indexes. Translate audio samples and presentation timestamps at boundaries. Keep source color, orientation, channel layout and sample rate with the buffers. Limit preview caches by bytes. Use the shared Simple command history for reversible edits. Save a project graph that references immutable source identities and can locate a moved file with user confirmation.

A codec provider declares accepted formats, supported profiles, memory domains, hardware limits, precision and fallback behavior. For a CPU fallback after device loss, restart from a known independently decodable point. Do not splice incompatible encoder outputs. If safe resumption is unavailable, restart into a new staging file with visible progress. Keep the original output intact.

Run 24, 25, 30 and 30000/1001 fps fixtures, variable frame timestamps, 44.1 and 48 kHz audio, rotation, alpha and missing frames. Proposed P2 acceptance is end-to-end drift within one output frame over a 30-minute reference export, exact frame count on constant-rate fixtures and zero missing audio blocks in the lossless test. Compare pixels exactly for lossless CPU paths and against a declared per-codec tolerance for lossy output. Record dropped preview frames separately.

## 5. P2 server and storage roles

| ID and role | Prerequisites | Implementation and exit test |
|---|---|---|
| S21 · Network edge | S01, S11, S12, S14 | Extend Simple Web with reverse proxy routes, balancing, backend health, connection drain, bounded retries, certificate reload and service discovery. Remove an unhealthy backend without duplicating a submitted write. Verify both GUI and TUI observe the same active route revision. |
| S22 · Local storage | C11, F03, F08 | Implement pooled volumes, software mirroring first, resize, thin provisioning, quotas, scrubbing and replacement. Validate device identity, independent failure domains and flush ordering. Remove a member under load, recover from a reboot mid-rebuild and verify data before declaring healthy. |
| S23 · Replication and backup | S22, C11, C12 | Add full and incremental snapshot transfer, bounded retention, remote durability, recovery jobs and scheduled restore verification. Interrupt transfer, restart both endpoints and recover only a complete verified generation. |
| S24 · File and object services | S12, S22, C11 | Expose the tested NFS or SMB subset, durable multipart object access, listing, conditional writes and version retention. Verify independent clients, quotas, concurrent rename, access revocation and failed upload cleanup. |
| S25 · High availability | S21, S23, S14, C13 | Implement a three-voter reference configuration, leader changes, quorum-backed leases, independent fencing and controlled promotion. Demonstrate that a partition never produces two successful writers. |
| S26 · Container networking and storage | S13, S11, C13 | Extend the existing orchestrator with persistent endpoint and mount leases, address allocation, per-workload limits and agent reconciliation. Qualify OCI behavior independently from CNI and CSI adapters. Recreate a worker after controller loss without duplicate mount or address allocation. |
| S27 · Hardware and fleet operations | C12, C13, S14, D27 for firmware | Add hardware telemetry, structured alerts, optional SNMP export, BMC inventory, approved Redfish operations, staged provisioning and maintenance windows. Reject a stale target selection. Test loss of the management network without disrupting workloads. |
| S28 · Enterprise identity and continuity | S12, C12, C13 | Add directory federation, delegated administration, certificate lifecycle, service identities and scoped policy distribution. Demonstrate expiry, renewal, group removal, directory outage, local recovery and audit redaction across a mixed fleet. |

### 5.1 Volume and replication protocol

Build on the P1 mount and extent authorities. Keep a versioned mapping of volume generation, extent range, device instance and membership. A failed rebuild cannot publish a healthy copy. Persist a dirty-region map or intent record before acknowledging affected writes, and document the durability guarantee of each layout. Keep metadata and emergency space available when thin pools fill. Reject overlapping writable grants.

A snapshot is a stable filesystem generation. An application-consistent snapshot also requires a successful service checkpoint or quiesce hook. Label the consistency level. Protect the base while an incremental stream references it. `SendRecvExt.send_full` and `send_incremental` currently return byte arrays in the reviewed API. Add a bounded streaming extension for large datasets and retain the old shape only for safely bounded compatibility calls.

| Step | Owner and durable record | Recovery condition |
|---|---|---|
| 1. Prepare | Source pins dataset ID, base and target generation, format, consistency level and transfer ID. | Refuse an incorrect base or incompatible receiver before copying. |
| 2. Stage | Destination reserves capacity and opens an unpublished generation. | Existing readable generation stays intact. |
| 3. Transfer | Numbered, bounded records contain extent identity, length and integrity metadata. Store the highest verified durable range and gaps. | Resume only after matching both generation identities and verified progress. Repeated records must match. |
| 4. Validate | Receiver checks record coverage, metadata, expected content, permissions and volume compatibility. | On a mismatch retain the prior generation and record the failed range. |
| 5. Commit | Flush data and metadata, atomically advance the visible generation and persist the commit receipt. | A lost acknowledgment triggers a status query. Transport completion alone cannot advance the source retention cursor. |
| 6. Restore | Mount a clone separately, run file comparisons, permission checks and real database/application queries. | Release temporary pins after verification and retention checks. Alert on restore failures. |

Keep an independent versioned backup even when a replica is healthy. Test operator deletion, propagation of a bad update, unavailable key references and restoration to an empty destination. An encrypted replication stream and a bootable encrypted system disk require separate evidence.

### 5.2 Service continuity and failover

Use a small replicated metadata service for membership, desired state, placement leases and monotonic writer epochs. Pick an existing qualified Simple implementation if available at intake. Otherwise implement an isolated consensus provider with persistent term, log, snapshot and membership tests. Transfer large files and disk blocks outside the consensus log.

**Promotion sequence.** Detect loss → obtain a quorum decision → prove old-writer exclusion through the storage target or independent fencing → check candidate durability against the configured recovery point → install a strictly newer epoch → promote → run a real write/read probe → switch routing. Refuse promotion when fencing or durability cannot be proven. A returning member rejoins read-only and resynchronizes before eligibility. Never infer safe ownership from a missed heartbeat alone.

| Deployment profile | Proposed objective for a controlled test | Proof |
|---|---|---|
| Stateless web | Route new requests to healthy nodes within 30 s | Measure from injected failure to repeated successful requests, with retry and duplicate counts. |
| Synchronous replicated database | Zero acknowledged committed writes lost under the declared single-node failure model, service restored within 120 s | Acknowledge only after required durable replicas confirm. Compare clients' committed sequence IDs after promotion. |
| Asynchronous recovery site | Recovery point at most 5 min and recovery time at most 30 min on a named dataset and link | Record last durable generation, actual lag, restore duration, data loss and application readback. Refuse an out-of-policy automatic cutover. |

These are initial engineering objectives. Publish capacity, topology, consistency level, clock quality and measured outcomes alongside each result. Rehearse restore from backup when quorum cannot be recovered. Use [etcd disaster recovery](https://etcd.io/docs/v3.6/op-guide/recovery/) as a reference for distinct cluster identity and stale-member handling.

### 5.3 Network and workload ownership

Simple Web owns routes and request handling. The network service owns addresses and forwarding. The placement controller owns desired workload state. Agents report actual target state. Store each endpoint, mount, process and lease by workload ID and attempt generation. Assign and persist resources before publication, then reconcile on reconnect. A timed-out launch with an unknown result must be inspected before a replacement starts.

Use DNS, DHCP, VPN, firewall and directory services from P1. Advertise independent protocol versions and optional features. Test the [OCI runtime specification](https://github.com/opencontainers/runtime-spec) with external consumers for every claimed operation. Require independent client tests before making NFS, SMB, S3, CNI, CSI or Kubernetes compatibility claims. A successful private Simple-to-Simple request establishes only that pair's behavior.

## 6. P3 desktop and hardware coverage

P3 support is declared by device model, feature and host. Add device families in response to the measured support backlog. Start with two different implementations of each class to expose vendor assumptions in the common driver API.

| ID | Work and design | Exit test |
|---|---|---|
| D31 · Application compatibility | Extend native SDK packaging and SOSIX/POSIX behavior first. Add optional Linux-personality or compatibility workers for selected applications. Keep loader, process, filesystem, graphics and audio translations in an isolated package with explicit limits. | Publish a versioned application matrix. Install, launch, open, edit, save, print or export, restart and uninstall named apps. Report unsupported operations separately. |
| D32 · Interactive graphics and gaming | Reuse the compositor and input pipeline. Add gamepad mapping, force feedback, relative pointer mode, low-latency audio, fullscreen timing and per-device profiles. Keep reduced motion and accessibility policies effective. | Test controller unplug under load, focus loss, audio continuity and restoration to desktop. Compare real input-to-presentation distributions against D16. |
| D33 · Specialized peripherals | Add USB-C dock and display events, Thunderbolt-class external device policy, tablets, pens, removable readers and phone MTP transfers. Share hotplug, descriptor parsing, power negotiation and detach code where the bus permits. | Attach a dock with storage, input and multiple displays. Disconnect during copy, verify bounded errors, no stale mappings, restored focus and no duplicate device after reconnect. |
| D34 · Board and accelerator expansion | Extend ARM64, RV64 and x86-64 board profiles, GPU providers, hardware video engines, thermal management and energy-aware scheduling. Bind per-feature support rather than a single vendor flag. | Prove real device enumeration, command completion, readback and recovery. Test thermal and power events without violating storage flush or media fence rules. |
| D35 · Advanced workstation media | Add multi-device capture, high-bit-depth color pipelines, high-resolution proxies, shared review and optional remote render jobs. Reuse D24 project format and job recovery. | Open a project locally and remotely, transfer only authorized assets, compare export results, cancel a worker and resume from a verified checkpoint. |

**Driver extension procedure.** Put reusable descriptors, state machines, packet layouts and data conversions in a pure Simple module. Put access to registers, OS APIs and firmware behind the admitted target adapter. Add no-allocation fixtures for parsing and queue limits, then test the same data on a real device. Publish the bus, device ID, firmware, features, power states and reset scope. A provider-specific feature uses a negotiated typed extension. Avoid expanding general `ioctl` commands into the normal app API.

**GPU evidence.** Keep software, hosted GPU, QEMU host offload, QEMU guest Vulkan and bare-metal GPU execution separate in every benchmark. A [QEMU VirtIO GPU](https://www.qemu.org/docs/master/system/devices/virtio/virtio-gpu.html) run proves its selected VM path. Require device identity, submission, completion, presented frame or compute readback, and a role-specific correctness comparison for physical claims. Record fallback reasons and performance under the backend actually used.

## 7. P3 distributed systems and virtualization

### Work packages

| ID and role | Depends on | Implementation and proof |
|---|---|---|
| S31 · Storage fabric | S22, S23, S25 | Add path groups, iSCSI and NVMe-oF providers by negotiated transport, optional RDMA where qualified, and separate initiator and target packages. Verify stable device identity under path failover. Do not duplicate an ambiguous write. |
| S32 · Distributed storage | S23–S25, S31 for remote block access | Version placement maps, replicate across failure domains, implement repair, rebalancing, tiering and optional erasure coding. Test loss and return of a node during rebalance. Verify a snapshot and restore through a separate reader. |
| S33 · Native hypervisor | F03–F05, S13, S14 | Add a hardware virtualization provider on one CPU family, beginning with a serial guest and virtual block/network. Support VM lifecycle, console, quotas and clean teardown. Demonstrate a guest boot and a second independent guest on the same physical SimpleOS host. |
| S34 · Passthrough and accelerators | S33, D34 for GPU | Assign entire isolated groups under explicit policy. Add mediated GPU and NIC profiles with bandwidth and memory limits. Test device reset, VM death, rejection of an unsafe topology and reattachment to a clean owner. |
| S35 · VM migration | S25, S33, S23 or consistent shared storage | Start with cold migration, then pre-copy memory and transfer device state for a homogeneous compatibility set. Test pre-commit abort and post-commit recovery. Require exactly one writer and one running owner after reconciliation. |
| S36 · Large fleets | S26–S28, S25 | Add regional controllers, bounded inventory snapshots, placement constraints, rolling updates, budgeted retries and disconnected operation. Exercise staged deployment, pause and repair during controller loss. |
| S37 · Site recovery | S23, S25, S32, S36 | Add policy-controlled failover and failback, independent restore credentials and documented recovery media. Run a site-loss exercise from a blank control environment. Prove data consistency, routing recovery and declared recovery objectives. |

### 7.1 Distributed storage design

A volume or object keeps a stable ID across physical paths. Verify identity, block size, capacity and generation before merging multiple paths. Persist the write epoch at the serving boundary. Route a failed read through a healthy equivalent path only if the read's consistency level can be preserved. If a path fails after a write was submitted, use the operation journal to reconcile it before retry.

Use quorum for membership, placement epochs and ownership. Place replicas or shards across explicitly labeled devices, hosts and sites. Transfer a new copy, verify it, durably publish the new placement and only then retire the previous copy. Track repair debt, remaining fault tolerance, capacity pressure and per-tenant bandwidth. Throttle background work when foreground latency or free space crosses configured limits. Never discard the last verified copy to satisfy a capacity target.

Add deduplication, compression and tiering as optional extent policies. Include reference counts, snapshot pinning, reclamation after crash and key availability in the tests. Compare raw and effective capacity, CPU time, write amplification, recovery time and p99 latency on the same dataset. Surface the performance cost when an optional policy is enabled.

### 7.2 Native VM design

**Protection layer.** Add only architecture-required mechanisms for guest execution contexts, stage-two memory mappings, exit delivery, interrupt injection and time controls. Start with one hardware mode on one board. Enforce VM identity, mapping bounds and object lifetimes in the kernel. A user-space VMM owns virtual firmware, device models, scheduling policy, snapshots and migration. Device workers receive only their assigned queues and buffers.

**Provider selection.** Offer the same typed VM management contract to a hosted QEMU adapter and to the native VMM. A hosted provider exposes its real acceleration mode and capabilities. Probe extensions explicitly, following the capability model illustrated in the [KVM API](https://docs.kernel.org/virt/kvm/api.html). Never make a Linux-specific ioctl part of the portable Simple interface.

**Minimum sequence.** Create a VM with a memory quota, add one vCPU, map a bounded guest image, run a serial workload, handle timer exits and destroy the VM. Next boot a full guest with virtual storage and networking, add SMP, suspend and restore. Track pinned pages, interrupt bindings, pending I/O and idle host CPU after every destroy. Add passthrough only after this sequence passes without it.

### 7.3 Migration ownership

| State | Running owner | Exit condition |
|---|---|---|
| Prepare | Source | Destination verifies CPU model, firmware, page size, storage generation, device state versions, network identity and capacity. Block unsupported passthrough. |
| Copy | Source | Copy initial memory and bounded dirty rounds. If convergence fails, return to source or offer a scheduled cold move. |
| Stop and seal | Neither runs | Pause source, drain I/O and record final CPU, device, timer and memory state. Persist a recoverable seal. |
| Transfer ownership | Neither runs | Fence the old writer, commit the new owner and epoch through quorum, then verify destination access. |
| Resume and verify | Destination | Start only with the committed epoch. Verify guest application continuity, a single network owner and a real durable write. |
| Retire | Destination | Release old memory, endpoint and device reservations after the post-move health check. |

Before the ownership transfer, an abort may resume the source only if it retains valid authority and the destination cannot run. After transfer, recover the committed destination or perform a fenced reverse transfer. An ambiguous commit requires reading authoritative state before either host runs. Use [QEMU's migration framework](https://www.qemu.org/docs/master/devel/migration/main.html) as a reference for versioned device state. Measure downtime, total bytes, dirty rate, lost sessions and duplicate effects per workload.

### 7.4 Distributed rollout

The controller records desired image digest, configuration revision, required features, placement and rollback compatibility. A target agent selects approved local providers and reports actual package and job state. Keep local service survival independent of the controller connection. A disconnected node can continue its existing workload within policy but cannot assume a new exclusive role without valid authority.

Use one development host, then a small canary group, a failure-domain-limited cohort and broad deployment. At each step compare error rates, boot health, actual device support and pressure against the prior cohort. Stop on data loss, unauthorized effects, unbounded retries, duplicate writers or failures of the advertised recovery path. A database format change needs an explicit recovery strategy before broader activation.

## 8. GUI, TUI and host support

### Common client behavior

Each extension supplies `app.interface.sdn`, `cli.interface.sdn`, `ui.interface.sdn`, `config.schema.sdn` and an authority policy through the [existing CID model](https://github.com/ormastes/simple/blob/6d7c386439aaebfbb3fb645eeabaab2fedb0810e/src/lib/common/structural/cid_types_v1.spl). Bind resources and commands through the Simple App Interface. The service validates resource generation, authority and expected revision. The same request ID follows the job into status, audit and readback. GUI, TUI and optional web administration may differ visually. They share names, defaults, validation, safe confirmations, permissions, help and results.

| Workflow | GUI | TUI, CLI and remote equivalent | Independent proof |
|---|---|---|---|
| Print, scan and capture | Preview, device picker and visible consent | Enumerate devices, submit an approved document, inspect queue and cancel. Request local consent where required. | Device job status or reopened output file |
| Media editing | Color canvas, timeline and waveform | Inspect tracks, edit by timecode, apply a named preset, export and monitor. A color-critical preview requires a display. | Reopen the project and exported media |
| Storage expansion | Device graph and capacity forecast | Text topology, impact table, plan revision and apply | Read device geometry and remount after reboot |
| Replication and recovery | Generation timeline and restore wizard | Select source generation, dry run, confirm destination, watch and verify | Restore into an independent namespace and query the application |
| Cluster promotion | Topology and maintenance view | Show voters, lag, fencing proof and current writer, request controlled switchover | Independent client checks ownership and committed data |
| VM management | Console, configuration, placement and live progress | Serial console, create, inspect, pause, migrate, resume and destroy | Guest-side workload and lease records |
| Fleet updates | Cohorts, health comparison and pause | List nodes by revision, preview, advance or pause a cohort | Target receipts and observed workload versions |

For visual-only operations, declare `CidSurfaceExemptionV1` with a reason and accessible alternative where possible. On narrow terminals show target, state, impact and next safe action before secondary metrics. Keep secret values out of logs and clipboard history. Represent missing hardware, a pending permission prompt, stale data, disconnection and an unknown effect distinctly. A remote client cannot grant consent on behalf of the person whose screen or microphone is being accessed.

### Host implementation order

| Target | Build locally first | Remote path or restriction |
|---|---|---|
| SimpleOS physical | Class drivers, native packages, file services, rendering and eventually native VMM | Prove device-specific effects locally. Keep rescue administration available remotely and on serial. |
| SimpleOS QEMU | Deterministic device and crash tests, installer, desktop, virtual disks and small clusters | Device emulation and host offload are separate claims. A cluster on one host cannot establish independent failure domains. |
| Linux | Primary hosted reference for apps, media, print, filesystem fixtures, QEMU management and orchestrator | Isolate host API calls in SOSIX providers. Local administrative actions need host permissions. |
| Windows | Native GUI/TUI, printer and camera adapters, file import/export, remote administration | Use supported host facilities for VM or storage operations. Declare unsupported operations when an adapter is absent. |
| macOS | Native GUI/TUI, audio/video, color, printing, remote jobs and supported VM provider | Respect host privacy prompts and device availability. Record native versus software acceleration. |
| FreeBSD | Headless tools, monitoring, backup, file transfer and remote control | Enable GUI, local storage mutation and virtualization only with tested providers. |

Default to the current machine. Require visible target selection for remote actions. Show the worker's actual OS, board, device and backend. Never substitute a local disk, printer or VM after a remote failure.

## 9. Delivery and qualification

### Release automation

Build the common contract fixtures once with a pinned Simple SDK. Have each product CI job consume those fixtures, build its SPK, and run adapters on the claimed host. Have the SimpleOS image job consume those exact artifacts and run fresh-install, update and removal tests. Promote a catalog entry only for the combinations that have receipts. Keep the prior signed generation available for compatible rollback. Record unresolved support cases in the owning product tracker and link any shared SDK or OS issue.

For every new plugin, test a current and previous compatible client, a deliberately incompatible manifest, missing authority, a missing provider and an interrupted replacement. Include interface help, config defaults and capability visibility in the comparison. Keep compile-only, hosted, virtual guest, remote and physical evidence distinct.

### Merge sequence

| Wave | Work to integrate | Acceptance before promotion |
|---|---|---|
| A · Shared extension path | Validate P1 receipts, package metadata and compatibility. Deliver one print job and one read-only storage inspection through GUI, TUI and CLI. | Same semantic requests, authority result and readback on hosted Linux and a SimpleOS target. |
| B · P2 independent features | D21–D23, D26–D27, S21–S22, S26–S28 as their dependencies pass | Install and remove each role independently. Capture missing-device, user-denial, service restart and interrupted-upgrade evidence. |
| C · P2 workflows | D24–D25, S23–S24, then S25 | Export and reopen media. Restore a replica and demonstrate single-writer failover. Publish supported operation and backend lists. |
| D · P3 first providers | D31–D34, S31, S33 and S36 | Run application compatibility fixtures, board captures, multipath tests, first native guest and bounded fleet rollout. |
| E · P3 integration | D35, S32, S34, S35 and S37 after prerequisites | Complete distributed repair, assignment and migration fault tests, then a full recovery exercise. |

### Test design and evidence

- **Unit and property tests.** Generate SSpec cases for unsupported features, major and minor versions, bounded buffers, queue wrap, stale generations, duplicate commands and cancellation races. Test schema migration with a previous valid package and an intentionally incompatible candidate.
- **UI and integration.** Exercise real GUI hit testing, focus, keyboard, pointer, Korean input, accessibility, resize and actual smux PTY sessions. Compare the selected device, command, observed effect and final revision across surfaces. Keep screenshots and terminal captures paired with service evidence.
- **Fault injection.** On disposable targets stop a worker before submission, after submission, during flush and after commit but before reply. Test disk full, path loss, unplug, slow consumers, membership change, clock skew, controller restart and quorum loss. Record the safe next action in both interfaces.
- **Formal work.** Use TLA+ for single-writer epochs, snapshot pinning, migration ownership and stale rollout actions. Use Lean for extent bounds, generation comparisons, nonoverlap and valid state transitions where applicable. Turn counterexamples into deterministic SSpec tests. Distinguish a written model from a completed verifier run.
- **Performance.** For each role use a fixed dataset, topology, firmware, build and warmup. Capture five paired runs and individual percentiles, queue depth, CPU, resident and pinned bytes, storage amplification, network volume, idle wakeups and install size. Test with optional packages absent, installed but idle and actively serving. Require the P0–P1 base to retain its existing budgets.
- **Soak.** Propose 24 hours for mixed P2 workloads and 72 hours for a P3 cluster candidate. Include a scheduled upgrade, controller restart and recovery during the run. Require bounded memory and queues, no leaked mappings, no lost acknowledged data within the declared model and no overlap of exclusive writers.

### Example release record

```text
Work          S23, interrupted incremental transfer
Prerequisite  C11 public snapshot, S22 durable volume, verified base generation
Run tuple     source SHA, SDK digest, SPK digest, two target IDs, actual providers
Stimulus      stop receiver after final flush and before acknowledgment
Expected      query reports committed generation, retry publishes no duplicate
Observe       remote job ID, generation, reopened files, DB query, retained base
UI evidence   GUI job detail, PTY transcript, CLI structured result, same revision
Verdict       pending until independently observed on each declared target
```

Keep links from each work ID to its requirement, issue, design decision, SSpec, artifact, live run and recovery result. Record partial support at operation granularity. Block a role's release when it cannot restore data, recover authority or report an uncertain outcome correctly. A blocked physical board can coexist with a qualified hosted package if both claims are labeled precisely.
