# Plan 2 — SPM, Universal Installer, Ecosystem Distribution and App/Store Cooperation

> [!NOTE]
> The pasted text of Plan 2 in the originating CLI request was truncated by the 192 KiB input buffer (`<truncated 128674 bytes>`).
> This document faithfully reconstructs Plan 2 from canonical repository authorities and every cross-reference emitted by the verbatim companion plans:
> - [Plan 1 — Simple Universal Installer and Deployment Lifecycle](simple_universal_installer_plan.md) (§§1, 3.1, 4.5, 6.1, 8)
> - [Plan 3 — Simple Orchestrator: Network Boot, Host OS Provisioning and SSD Boot/Cache Fleet](simple_orchestrator_network_boot_and_host_provisioning_plan.md) (§§3, 7.2, 7.4, 9: `SPM-I01`, `§3.1`, `§3.4`, `§3.5`)
> - [Simple and SPM distribution completion plan (2026-12-20)](simple_spm_distribution_completion_2026-12-20.md)
> - [Simple Registry, Package Manager, and Release Distribution](../../../05_design/infra/simple_registry_package_distribution.md)
> - Live source tree on `release/1.0.0` (`64ae04f2f57`): `src/app/spm/**`, `src/app/pkg/**`, `src/app/install/main.spl`, `src/app/portal/**`, `src/app/simple_web_server/**`, `src/lib/nogc_sync_mut/package/store.spl`.
>
> Replace this reconstruction in-place if the full verbatim Plan 2 text is supplied later.

**Date** · 2026-12-27 (KST)
**Target** · Simple ecosystem, `release/1.0.0` integration.
**Related plans** · [Plan 1 — Universal installer](simple_universal_installer_plan.md) · [Plan 3 — Orchestrator boot and storage](simple_orchestrator_network_boot_and_host_provisioning_plan.md) · [Carbon Master Replan](spm_installer_services_orch_netboot_carbon_replan_2026-12-27.md).
**Goal** · Cooperate cleanly between SPM (`src/app/spm`), canonical package core (`src/app/pkg`), durable generation store (`std.nogc_sync_mut.package.store`), the Universal Installer (Plan 1), existing servers/apps/libs (web server, daemon, AppStore/Portal), and Orchestrator provisioning (Plan 3) — with one verified resolution/artifact authority and zero duplicate package managers or placeholder installs.

---

## 1. Boundary & Ownership Contract

| Layer | Owner | Responsibilities | Must NOT Own |
|---|---|---|---|
| CLI Compatibility & UX | `src/app/spm/*`, `src/app/install/main.spl` | Parse `spm` subcommands (`init`, `install`, `store`, `appstore`, `daemon`/`service`, `web`, `search`, `info`, `pack`, `publish`, `sdk`, `tools`, `libs`, `plugins`), prerelease policy flags, human/SDN/JSON output | Duplicate SemVer solver, raw `rt_*` filesystem calls, privileged OS service mutation without Plan 1 adapter |
| Package Core & Trust | `src/app/pkg/*` | Authenticated registry snapshot/shard decoding, Ed25519 signature checks, dual-hash digest verification, transitive dependency graph solving, lockfile codecs (`package.lock.sdn`), SPK/SPK1 packing | UI/portal rendering, arbitrary shell hooks, mutable global search paths |
| Durable Store | `src/lib/nogc_sync_mut/package/store.spl` + `src/app/spm/store_manager.spl` | Exclusive writer-locked, journaled two-phase generation commits, physical readback verification, crash recovery, leases, GC, rollback, receipt persistence | Trust decisions from unverified filenames or URLs |
| Universal Installer | `src/lib/common/install/*`, `src/lib/nogc_sync_mut/install/*` (Plan 1) | `InstallIntentV1` / `InstallPlanV1` / `InstallReceiptV1`, `ServiceProviderV1`, `WebDeploymentV1` CAS route snapshots, `UpdateCoordinatorV1` | Package graph resolution, remote registry moderation |
| Web Host / Portal / AppStore | `src/app/simple_web_server/*`, `src/app/portal/*` | Static/SSR/proxy site loading from durable web mounts, AppStore catalog browsing (`/appstore`, `/packages`, `/api/v1/appstore/catalog`), shared `/management/v1/*` console | Package signing, arbitrary shell execution, cross-tenant file access |
| Split Ecosystem Repos | `ormastes/simple-{caret-suite,os,ide,browser,restaurant,payment,erp}`, `simple.nvim`, `slang` | Product source, upstream releases, product-specific health checks and migrations | Edits to frozen legacy paths in `ormastes/simple` without `Allow-Frozen-Legacy-Update` |

---

## 2. Store, Catalog, and Marketplace Architecture

- **Canonical descriptor (`simple-spm-install-descriptor/1`):** Declares `pkg_id`, `version`, `kind` (`lib`, `app`, `server`, `web_server`, `daemon`, `appstore`, `tool`, `plugin`), `entry_path`, `source_path`, `channel`, optional `daemon` spec (`service_name`, `args`, `health_probe`, `stop_timeout_ms`, `start_policy`), optional `web_server` mount spec (`site_id`, `host`, `path_prefix`, `mount_kind`, `upstream_port`, `static_root`, `health_path`, `tls_enabled`), and optional `appstore` listing metadata (`display_name`, `summary`, `category`, `tags`, `repository_url`, `license`, `install_hint`).
- **One local store layout (`$SIMPLE_STORE_DIR`, default `~/.local/share/simple/store`):**
  - `catalog.sdn` — validated registered descriptors + merged built-in ecosystem catalog projection.
  - `packages/<pkg_id>/generations/<gen_id>/` — immutable verified files + `.gen_manifest.sdn`.
  - `packages/<pkg_id>/active.pointer`, `store.journal`, `leases/` — crash-consistent two-phase commit state managed by `std.nogc_sync_mut.package.store`.
  - `packages/<pkg_id>/.simple-spm-store-receipt.sdn` — receipt binding `pkg_id`, `version`, `kind`, `generation`, `checksum`, `file_count`, `installed_at`, `source_path`.
- **Web server mounts (`$SIMPLE_WEB_SITES_DIR`, default `~/.local/share/simple/web/sites`):** Per-site SDN descriptors + `sites_index.sdn`, consumed by `simple_web_server` via additive `hosted_web_server_config_with_sites(cli, sites_dir)`.
- **Daemon registrations (`$SIMPLE_SERVICES_DIR`, default `~/.local/share/simple/services`):** Per-service SDN descriptors aligned with `daemon_base`, with portable unit renderers for Linux systemd user units, macOS launchd plists, FreeBSD `rc.d`, and SimpleOS service manifests.
- **AppStore & Management Portal (`src/app/portal`):** Reads live data from `builtin_catalog` + local store catalog; exposes `/packages`, `/packages/:name`, `/appstore`, `/api/v1/packages`, `/api/v1/appstore/catalog`, and Plan 1 §4.6 `/management/v1/*` routes with HTML escaping, ETag/`If-Match`, bounded pagination (`<= 100`), and idempotency conflict detection (`409`).

---

## 3. Active Install Dispatch, Version Comparison & Upgrade Handoff

### 3.1 Active Install Dispatch Routes

Every `spm install` / `simple install` invocation routes deterministically to a single owner:

1. **Project dependency install (no selector):** Reads `package.sdn` (or legacy `simple.sdn`), delegates to `app.pkg.install.install_package_layout` using `package.lock.sdn`.
2. **Store install (`--store` / `--store-dir=<dir>` or `spm store install`):** Validates descriptor, commits a durable generation via `std.nogc_sync_mut.package.store`, writes `.simple-spm-store-receipt.sdn`, and optionally registers daemon descriptor (`--daemon`) and/or web mount (`--web-mount`).
3. **SDK / Tools / Libs / Plugins (`sdk`, `simple`, `tools`, `libs`, `plugin`):** Delegates to `app.pkg.tools_gh_cli` and `app.pkg.sdk_install` with SHA-256 verification and `tools-install.sdn` receipts.
4. **Scoped registry package (`@scope/name[@ver]`):** Delegates to `app.pkg.registry_install_cli` with signed snapshot/shard/sidecar verification and transitive graph activation.
5. **Split ecosystem package (`simple-caret-suite`, `simple-browser`, `simple-ide`, `simple-os`, `simple-restaurant`, `simple-payment`, `simple-erp`, `simple.nvim`, `simple-media-editor`):** Attempts published release archive first via `download_and_install_split_repo_release`; falls back to pinned Git source only on `NotPublished` (never on verification failure or explicit `--binary-only`).
6. **Legacy placeholder removal:** `src/app/spm/installer.spl` must NOT emit placeholder `src/mod.spl` files or call raw `extern fn rt_mkdir`/`rt_file_write_text`/`rt_file_exists`; it must use sanctioned `std.nogc_sync_mut.io.{dir_ops,file_ops}` facades and fail closed on missing source payloads.

### 3.2 Package & Catalog Discovery (`spm search` / `spm info`)

- Replaces the `"registry search not yet connected"` stub.
- Queries both local/configured durable store catalog (including built-in ecosystem catalog) and canonical split-repo entries, filtered by `--kind=<kind>`, `--category=<cat>`, and `app.spm.prerelease_policy` (`stable` by default; `--beta`/`--rc`/`--prerelease` opt-in).
- Emits canonical SDN by default and structured JSON when `--json` is passed.

### 3.3 Archive Discrimination & Digest Binding

- Keep tar/gzip distribution `.spk` distinct from typed native `SPK1` (`spk-executable/1`, `spk-library/1`, `spk-installer/1`) and `.swa` web bundles.
- Require matching SHA-256 sidecar verification before extraction, activation, or web/service registration.
- Never allow path traversal (`..`, `\`, leading `/`, control characters, or symlink escapes).

### 3.4 Authoritative Version Comparison & Channel Policy

- All upgrade checks and search/download filters use proper numeric SemVer precedence (`major.minor.patch` with prerelease precedence per SemVer 2.0.0) — never string inequality (`!=`).
- `beta`/`rc` versions are excluded from default search and upgrade suggestions unless explicitly opted in via `app.spm.prerelease_policy` or CLI flags (`--beta`, `--rc`, `--prerelease`).
- An older release must never be presented as an upgrade over a newer installed version.

### 3.5 Upgrade Handoff to Native Owners

- SPM suggests updates through Plan 1's `UpdateCoordinatorV1` (read-only snapshot at startup, background check after readiness, prompt on next launch only).
- Execution hands off to the owning installer:
  - **SPM-managed package:** `spm store install <pkg> --version=<ver>` (atomic generation commit + receipt + rollback option).
  - **OS-native installer (`.deb`/MSI/`.pkg`/FreeBSD `pkg`):** Invoke or direct user to the native package manager / signed installer.
  - **Mobile store (Android Play / iOS App Store):** Open store channel; never self-replace signed binaries.
  - **Fleet/diskless hosts (Plan 3 §7.4):** Controller pins signed image generation; canary upgrade with health rollback.

---

## 4. Work Packages (`SPM-I01..SPM-I08`)

| ID | Priority | Scope & Acceptance |
|---|---|---|
| `SPM-I01` | P0 | Verified artifact & canonical `simple-spm-install-descriptor/1` SDN schema with strict validation and rejection of traversal/invalid ports/control chars. |
| `SPM-I02` | P0 | Durable store manager (`src/app/spm/store_manager.spl`) over `std.nogc_sync_mut.package.store` (install, verify, rollback, GC, recover, status, uninstall) with `.simple-spm-store-receipt.sdn`. |
| `SPM-I03` | P0 | Replace raw `rt_*` stub in `src/app/spm/installer.spl` and `"registry search not yet connected"` stub in `src/app/spm/cmd_search.spl`; extend `SpmManifest` profiles/sections. |
| `SPM-I04` | P1 | Complete built-in ecosystem catalog (`config/spm/install_catalog.sdn`, `config/spm/service_inventory_v1.sdn` covering `SV-01..SV-91` H/G/S/X dispositions) + per-app/server `package.sdn` descriptors. |
| `SPM-I05` | P1 | Daemon/service installer (`src/app/spm/service_installer.spl`) + portable systemd/launchd/FreeBSD-rc/SimpleOS unit rendering aligned with `daemon_base`. |
| `SPM-I06` | P1 | Web server mount installer (`src/app/spm/web_mount_installer.spl`) + additive `simple_web_server` site loader (`hosted_web_server_config_with_sites`). |
| `SPM-I07` | P1 | Portal AppStore & shared `/management/v1/*` console routes wired to real catalog data with HTML escaping, ETag/`If-Match`, pagination, and idempotency `409`. |
| `SPM-I08` | P2 | Full cross-OS signed installer qualification, public registry publisher onboarding (`@ormastes/*`), and live store rollout (external host/credential gated). |

---

## 5. Acceptance Gates

- Zero edits to frozen migrated paths (`config/check/frozen_migrated_sources.sdn`).
- Zero raw `rt_*` env/process/fs bypasses in app leaf code (`scripts/audit/direct-env-runtime-guard.shs`).
- Deterministic unit, integration, and SPipe system tests covering descriptor validation, durable generation commit/rollback/GC/recovery, catalog completeness, daemon registration/foreign-owner preservation, web mount conflict/reserved-path rejection, portal AppStore/management API responses, and generated `doc/06_spec/` manuals with `0 stubs`.
