# Architecture — SPM Store and Ecosystem Install

- **Feature:** `spm_store_and_ecosystem_install`
- **Owner Layer:** `src/app/spm`, `src/app/install`, `src/app/simple_web_server`, `src/app/portal`, `config/spm`
- **Zero `src/lib/**` modifications** (reuses existing `std.nogc_sync_mut.package.store`, `std.nogc_sync_mut.service.daemon_base`, `std.nogc_sync_mut.io.*`, `std.common.crypto.sha256`, `std.common.json.value`, `std.common.web.html_escape`).

```mermaid
flowchart TD
  CLI["spm store / appstore / service / web / search / install"] --> DESC["install_descriptor.spl (simple-spm-install-descriptor/1)"]
  CLI --> CAT["builtin_catalog.spl + config/spm/install_catalog.sdn"]
  CLI --> STORE["store_manager.spl"]
  STORE --> PKGSTORE["std.nogc_sync_mut.package.store"]
  CLI --> SVC["service_installer.spl"]
  SVC --> DBASE["std.nogc_sync_mut.service.daemon_base"]
  CLI --> WEB["web_mount_installer.spl"]
  WEB --> LOADER["simple_web_server/sites_loader.spl"]
  LOADER --> WEBCFG["hosted_web_server_config_with_sites"]
  CAT --> APPSTORE["appstore_registry.spl"]
  STORE --> APPSTORE
  APPSTORE --> PORTAL["portal/controllers/{packages,api/packages}_controller.spl"]
  SVC --> MGMT["portal/controllers/management_controller.spl"]
  WEB --> MGMT
```

## Disjoint Module Boundaries
- `install_descriptor.spl`: pure validation & canonical SDN/JSON codec.
- `builtin_catalog.spl`: immutable first-party catalog mirroring `config/spm/install_catalog.sdn`.
- `store_manager.spl`: durable generation store & catalog index over `std.nogc_sync_mut.package.store`.
- `service_installer.spl`: foreign-owner-safe daemon registration & unit rendering.
- `web_mount_installer.spl`: normalized route conflict & reserved-prefix-guarded mount index.
- `appstore_registry.spl`: unified read projection for CLI & Portal controllers.
