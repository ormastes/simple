# SPipe Specification Manual — SPM Store and Ecosystem Install

- **Executable Spec:** `test/03_system/app/spm/feature/spm_store_and_ecosystem_install_spec.spl`
- **Feature ID:** `spm_store_and_ecosystem_install`
- **Requirements Covered:** `REQ-SPM-ECO-001` .. `REQ-SPM-ECO-006`
- **Stubs:** `0`

## Scenarios

### 1. Canonical Descriptor Round-Trip & Traversal Rejection (`REQ-SPM-ECO-001`)
Encodes and decodes `simple-web-server` via `simple-spm-install-descriptor/1` SDN and verifies that relative path traversal (`../escape`) is rejected.

### 2. Durable Local Store Commit, GC, and Rollback (`REQ-SPM-ECO-002`)
Commits three immutable generations (`gen-1`, `gen-2`, `gen-3`) via `std.nogc_sync_mut.package.store`, garbage-collects unreferenced `gen-1`, rolls back to `gen-2`, and confirms physical readback verification.

### 3. Built-In Ecosystem Catalog Completeness (`REQ-SPM-ECO-003`)
Verifies all 64 first-party entries (web servers, servers, daemons, apps, 24 library packs, and 10 split-repo AppStore listings) validate cleanly.

### 4. Daemon Registration & Foreign-Owner Protection (`REQ-SPM-ECO-004`)
Registers `simple-cache-daemon`, rejects removal by a foreign package, renders a portable systemd unit file, and removes the registration under the owning package.

### 5. Web Mount Registration & Additive Web Config (`REQ-SPM-ECO-005`)
Mounts `web-dashboard` into a temporary sites directory, verifies `hosted_web_server_config_with_sites` appends the route without altering `hosted_web_server_config`, and unmounts cleanly.

### 6. Live AppStore & Management Console v1 Endpoints (`REQ-SPM-ECO-006`)
Queries `/api/v1/appstore/catalog` confirming bounded pagination (`per_page <= 100`), checks `/management/v1/capabilities`, and verifies `Idempotency-Key` conflict rejection returns HTTP `409`.
