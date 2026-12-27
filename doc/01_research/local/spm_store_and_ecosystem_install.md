# Local Research — SPM Store and Ecosystem Install

- **Feature:** `spm_store_and_ecosystem_install`
- **Date:** 2026-12-27
- **Branch:** `work/rel100-spm-store-apps-servers-appstore-20261227`

## Existing Assets Reused
- `src/lib/nogc_sync_mut/package/store.spl` — crash-consistent generation store (`init_store`, `commit_generation`, `recover_journal`, `rollback_generation`, `gc_unreferenced_generations`, `read_active_pointer`).
- `src/lib/nogc_sync_mut/service/daemon_base.spl` — `DaemonConfig` (`pid_path`, `socket_path`, `max_hold_ms`).
- `src/app/spm/prerelease_policy.spl` & `prerelease_policy_store.spl` — SemVer beta/rc search & download policy enforcement.
- `src/app/spm/ecosystem_repos.spl` — split ecosystem repo registry under `ormastes/*`.
- `src/lib/common/web/html_escape.spl` — canonical `html_escape_core`.
- `src/lib/common/json/value.spl` — structured JSON serialization.
- `src/lib/unit_manifests/*/simple.sdn` — 24 aligned library pack manifests.

## Gaps Identified & Closed
1. `src/app/spm/installer.spl` used raw `extern fn rt_mkdir`/`rt_file_write_text`/`rt_file_exists` and fabricated placeholder `src/mod.spl` files.
2. `src/app/spm/cmd_search.spl` printed `"(registry search not yet connected)"`.
3. No canonical `simple-spm-install-descriptor/1` SDN schema or durable local store manager wrapping `std.nogc_sync_mut.package.store`.
4. No built-in first-party catalog or Plan 1 §4.1 `SV-01..SV-91` SDN disposition ledger.
5. No portable daemon/service unit renderer or web mount installer with reserved prefix guards.
6. Portal `/packages` and `/api/v1/packages` returned hardcoded empty arrays; `/appstore` and `/management/v1/*` routes were missing.

## Frozen-Source Boundaries Respected
All `phase1_frozen` prefixes in `config/check/frozen_migrated_sources.sdn` (`orchestrator`, `dev_server`, `devhub`, `llm_caret`, `scv`, `browser`, `ide`, `office`, `office_cli`, `src/os/`, etc.) remain untouched.
