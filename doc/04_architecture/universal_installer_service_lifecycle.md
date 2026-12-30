# Architecture — Universal Installer, Service Lifecycle & Deferred Updater

- **Feature:** `universal_installer_service_lifecycle`
- **Contract Version:** `install.simple/v1`
- **Date:** 2026-12-27

## Layering & Module Boundaries

```mermaid
flowchart TD
    subgraph Common["src/lib/common/install/ (00.common, pure)"]
        I["intent_v1.spl"]
        S["service_contract_v1.spl"]
        W["web_deploy_contract_v1.spl"]
        U["update_contract_v1.spl"]
    end
    subgraph Runtime["src/lib/nogc_sync_mut/install/ (I/O facades only)"]
        P["provider_v1.spl"]
        SP["service_provider_v1.spl"]
        WD["web_deploy_v1.spl"]
        UC["update_coordinator_v1.spl"]
    end
    DU["src/lib/nogc_sync_mut/desktop/updater.spl"]
    P --> I
    SP --> S
    SP --> I
    WD --> W
    WD --> I
    UC --> U
    UC --> I
    DU --> U
```

## Key Invariants

1. **Zero frozen-path edits:** All modules reside in non-frozen `src/lib/common/install/`, `src/lib/nogc_sync_mut/install/`, and `src/lib/nogc_sync_mut/desktop/updater.spl`.
2. **Facade-only I/O:** No raw `extern fn rt_*` calls. Uses `std.nogc_sync_mut.io.{env_ops,file_ops,dir_ops,process_ops}`, `std.nogc_sync_mut.io_runtime.{file_delete}`, `std.common.crypto.sha256.{sha256_text}`, and `std.common.sdn.{value,encode,parser}`.
3. **Single-owner safety:** `InstallProviderV1` checks existing receipt owner; `ServiceProviderV1` checks `simple-managed-owner:` marker before modifying or deleting any native unit file; `WebDeployEngineV1` uses CAS revision checks and protects sibling tenants and reserved prefixes (`/management/`, `/boot/`).
4. **Deferred update isolation:** `UpdateCoordinatorV1` enforces launch-boundary snapshots (`producing_launch_id != launch_id` and `committed_revision <= captured_revision`), so delayed background results from Launch A wait until Launch B/C.
