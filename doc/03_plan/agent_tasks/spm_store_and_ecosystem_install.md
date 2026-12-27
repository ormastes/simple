# Agent Task Breakdown — SPM Store and Ecosystem Install

- **Feature:** `spm_store_and_ecosystem_install`
- **Lane:** Lane B (exclusive worktree `simple-wt-rel100-lane-b-spm-store`)
- **Sidecar Lanes:** `N/A`
- **Merge Owner:** Coordinator (Wave 2 serialized integration)
- **Final Reviewer:** Coordinator exact-head PR diff review

| Task | Status | Deliverable |
|---|---|---|
| B-01 | Done | `src/app/spm/install_descriptor.spl` + unit spec |
| B-02 | Done | `config/spm/install_catalog.sdn`, `config/spm/service_inventory_v1.sdn`, `src/app/spm/builtin_catalog.spl` + unit spec |
| B-03 | Done | `src/app/spm/store_manager.spl` + unit spec |
| B-04 | Done | `src/app/spm/service_installer.spl` + unit spec |
| B-05 | Done | `src/app/spm/web_mount_installer.spl`, `src/app/simple_web_server/{sites_loader,config}.spl` + unit spec |
| B-06 | Done | `src/app/spm/appstore_registry.spl`, Portal controllers & `routes.sdn` + unit spec |
| B-07 | Done | `src/app/spm/{cmd_store,cmd_search,cmd_install,installer,manifest,main}.spl`, `src/app/install/main.spl` + unit spec |
| B-08 | Done | 16 non-frozen `src/app/*/package.sdn` descriptors |
| B-09 | Done | SPipe docs, integration spec, system spec, and `doc/06_spec` manual |
