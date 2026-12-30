# Non-Functional Requirements — Universal Installer, Service Lifecycle & Deferred Updater

- **Feature:** `universal_installer_service_lifecycle`
- **Date:** 2026-12-27

| ID | Category | Target | Verification Mechanism |
|---|---|---|---|
| `NFR-UNI-INST-001` | Safety / Security | Zero raw `extern fn rt_*` calls in new modules; all I/O and env reads go through `std.nogc_sync_mut.io.*` facades. | `sh scripts/audit/direct-env-runtime-guard.shs --working` & `--staged` |
| `NFR-UNI-INST-002` | Ownership Isolation | Zero edits to `phase1_frozen` paths in `config/check/frozen_migrated_sources.sdn` and zero edits to shared wave-2 files. | `sh scripts/check/check-frozen-migrated-sources.shs --working` |
| `NFR-UNI-INST-003` | Modularity | Every new `.spl` source file stays <= 800 lines, pure Simple, SDN-by-default. | File line count & `bin/simple lint` |
| `NFR-UNI-INST-004` | Latency / Zero Launch Wait | `update_coordinator_begin_launch_v1` performs only bounded local read-only cache inspection with zero network I/O. | Code inspection & unit spec |
| `NFR-UNI-INST-005` | Bounded Resource Usage | Staging payloads bounded by `max_stage_bytes` (default 16 MiB), receipts bounded at 1 MiB, service state at 256 KiB, update metadata at 256 KiB, snapshot at 2 MiB. | Constant guards & negative tests |
