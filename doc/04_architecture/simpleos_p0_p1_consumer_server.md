# Architecture: SimpleOS P0–P1 Foundation, Consumer Desktop & Server

Exokernel resource protection stays in the kernel; bus policy, drivers, filesystems, networking, desktop, packaging, and server roles run in user space behind typed SDK and SOSIX contracts. Kernel and driver code remain MDSOC-only; services and apps use MDSOC+ composition and never fork per OS.

<!-- sdn-diagram:id=simpleos-p0p1-arch -->
```sdn
diagram:
  id: simpleos-p0p1-arch
  kind: component
  title: SimpleOS P0-P1 Layered Architecture
  nodes:
    - { id: clients, label: "GUI / TUI / CLI / Web Admin (One App, One Host Interface)", group: app }
    - { id: sdk, label: "SDK: Plugin Negotiation + AppInterfaceRuntime + Locality", group: sdk }
    - { id: services, label: "Services: BlockHealth, DeviceRegistry, Supervisor, Pkg, Init, Net, Update", group: userland }
    - { id: sosix, label: "SOSIX Contracts: OperationId, CompletionQueue, HostLocality", group: contract }
    - { id: drivers, label: "Drivers (MDSOC-only): NVMe Queue Dispatcher, SMART/GUID, VirtIO", group: drivers }
    - { id: kernel, label: "Kernel (MDSOC-only): Caps, IOMMU, IRQ, DMA, IPC", group: kernel }
  edges:
    - { from: clients, to: sdk, label: "CID + revision + locality" }
    - { from: sdk, to: services, label: "scoped grants + Ok-only exec" }
    - { from: services, to: sosix, label: "DeviceRef + Session" }
    - { from: sosix, to: drivers, label: "queue-owned I/O" }
    - { from: drivers, to: kernel, label: "CapabilityKind grant" }
```

## Wave 1 Module & Interface Map

| Module | Profile | Key Additions |
|---|---|---|
| `src/lib/common/plugin/negotiation.spl` | `mdsoc` | `IfaceDigestPinV1`, `negotiate_scoped`, `verdict_admits_native_execution` |
| `src/lib/common/app_interface/authority.spl` | `mdsoc` | `authority_parse_policy_sdn` |
| `src/lib/common/app_interface/runtime.spl` | `mdsoc` | `APP_DEDUPE_MAX_ENTRIES`, `ExecutionLocality`, `HostTargetBanner`, `validate_target_mutation_dispatch` |
| `src/os/sosix/host/service_contract.spl` | `mdsoc` | `SosixOperationLocality`, `SosixOperationCapabilityV1`, `sosix_operation_allows_mutation` |
| `src/lib/nogc_sync_mut/driver/{manifest,registry}.spl` | `mdsoc` | `driver_class_to_os_class_id`, `suspend_at`, `resume_at`, `ioctl_at`, `unregister_at` |
| `src/os/services/device_registry/registry.spl` | `mdsoc_plus` | `DeviceRef`, `DeviceRegistryEntry`, `DeviceWatchResult`, instance-aware API, slot reuse, watch ring |
| `src/os/services/driver_supervisor/{device_grant_policy,supervisor}.spl` | `mdsoc_plus` | Dynamic capacity pools (`with_capacity`/`for_default_profile`), atomic reserve/commit/release, reconciled supervisor |
| `src/os/drivers/nvme/{nvme_async,nvme_health}.spl` | `mdsoc_only` | `NvmeCompletionDispatcher`, `NvmeSmartHealthLog`, `NvmeNamespaceDurableId` |
| `src/os/services/storage/block_health_service.spl` | `mdsoc_plus` | `BlockHealthService` (`os.block.health` / `storage.health.read`), generation-safe upgrade & rollback |
