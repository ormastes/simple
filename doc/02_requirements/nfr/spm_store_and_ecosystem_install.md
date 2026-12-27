# NFR Requirements — SPM Store and Ecosystem Install

- **Feature:** `spm_store_and_ecosystem_install`

| ID | Target | Verification |
|---|---|---|
| `NFR-SPM-ECO-001` | **Frozen-source isolation:** Zero edits to `phase1_frozen` prefixes listed in `config/check/frozen_migrated_sources.sdn`. | `sh scripts/check/check-frozen-migrated-sources.shs --working` |
| `NFR-SPM-ECO-002` | **Facade compliance:** Zero raw `rt_env_get`, `rt_process_run`, `rt_mkdir`, `rt_file_write_text`, or `rt_file_exists` in app leaf code. | `sh scripts/audit/direct-env-runtime-guard.shs --working` & `--staged` |
| `NFR-SPM-ECO-003` | **Security:** Path traversal (`..`, `\`, leading `/`), control characters, invalid ports (`< 1` or `> 65535`), reserved web prefixes (`/management/`, `/boot/`), and foreign service/site overwrites are rejected fail-closed. | Unit, integration, and SPipe specs |
| `NFR-SPM-ECO-004` | **Bounded API:** Pagination limits on AppStore and `/management/v1/*` are clamped to `<= 100`. | `appstore_and_management_controller_spec.spl` |
| `NFR-SPM-ECO-005` | **Modularity & SDN default:** All new `.spl` files are `<= 800` lines; SDN is the default serialization format with JSON as explicit export/API option. | Line-count check & codec specs |
