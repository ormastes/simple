# Feature Requirement Options: Remote Error Reporting, App Workspaces & SPM Deploy Menu

Status: **Draft Options — Pending User Selection**

Please select one feature option (`Option A`, `Option B`, or `Option C`). Under `AGENTS.md`, draft requirements are options and unchosen option files will be deleted once selected.

---

## Core Requirements Scope
All options address these capabilities requested by the user:
- **REQ-RER-001 (Default-Off Privacy & SDN Storage):** Remote error reporting defaults to `way: not`; user SDN (`~/.config/simple/error_report.sdn`) and project/tool SDN (`package.sdn` / `.simple/error_report.sdn`) persist settings cleanly.
- **REQ-RER-002 (Org Grouping & Per-Tool Overrides):** Config groups settings by `org` (`default_way`, `way`, `method`, `level`, `url`, `gh_repo`), with per-tool overrides supporting `way` (`not | ask | always | inherit`), `method` (`gh | http | spool`), `level` (`severe | error | warn | info`), `gh_repo`, and `url`.
- **REQ-RER-003 (Outbound `gh` & URL Dispatch with Preview & `ask` Prompt):** Wires `OutboxStoreV1` + `github_plan_publication_v1` to `gh issue` creation/linking and URL webhook dispatch, honoring severity thresholds and interactive `ask` confirmation with redacted draft preview.
- **REQ-RER-004 (`npm install` Consent Prompt):** During `npm install`, interactively asks whether to enable error reporting at **org** level or **this tool only** (or `not`, default `not`), skipping immediately if org config is already set or non-TTY/CI.
- **REQ-RER-005 (`simple` Self-Install Consent Initialization):** `simple` self-installer ensures user config exists with default `not`, and skips asking if already configured.
- **REQ-RER-006 (Interactive Policy Change Menu):** Guided terminal menu (`simple error-report menu` / `spm config error-report`) to inspect/change org policies, per-tool overrides, delivery methods, levels, and URL/GitHub targets.
- **REQ-RER-007 (All Shipped Tools Enabled for `gh` Error Reporting, Default `not`):** Every shipped Simple tool (all 23 tools listed in [error_report_tools.sdn](../../../config/tools/error_report_tools.sdn)) has GitHub (`gh`) error reporting capability enabled (`support: true`, `method: gh`, `org: ormastes`, `gh_repo: ormastes/simple`, `level: severe`), while strictly defaulting at runtime to `way: not` until opted in; stdio MCP/LSP servers keep `ask` mode queued to the local outbox instead of touching protocol `stdout`/`stdin`.
- **REQ-SPM-001 (App Workspace Specifier in `spm init` / `spm create`):** Specifies `binary_type` (`cli | tui | gui | service | lib | plugin`), argument mode (`no-arg | args | subcommands`), `tui_core` (`true | false`), and `error_report.support` (`true | false`, plus org/method/level/url defaults).
- **REQ-SPM-002 (Opt-Out Binary Hygiene):** Workspaces with `error_report.support: false` do not pull in remote reporting adapters or issue dispatchers.
- **REQ-SPM-003 (NPM-Like `spm deploy` Repo Menu):** Interactive menu (with `--yes` / `--dry-run` flags) walking authors through manifest check -> auth/`whoami` -> SemVer check -> target `.spk` `pack` -> preflight verify -> `register` -> release upload + `prepare-submission` for `simple_registry`.
- **REQ-SPM-004 (Fail-Closed Publication & Redaction Integrity):** Rejects invalid policies, `DO_NOT_TRACK=1` bypasses, tampered `.sha256` sidecars, unscoped registry packages, or unmasked secrets before any external call.
- **REQ-ACC-001 (`simd` Default `true` & `gpu_offload` Default `false` Across Default Config, Catalog & Manifests):** Built-in policy, `~/.config/simple/config.sdn` (`compute:` section), `~/.config/simple/compute_policy.sdn`, `SpmConfig`, [compute_policy_tools.sdn](../../../config/tools/compute_policy_tools.sdn) (all 23 shipped tools), and `spm init`/`create` `package.sdn` (`compute:` section) MUST default `simd` to `true` and `gpu_offload` to `false`.
- **REQ-ACC-002 (Org & Per-App Allow/Disallow Hierarchy & Untrusted Manifest Safety):** Default config, org policies (`org_policies`), and per-app policies (`app_policies`) allow setting `simd` and `gpu_offload` to `allow` (`true`), `disallow` (`false`), or `inherit`. An untrusted `package.sdn` alone MUST NOT self-escalate `gpu_offload` to `true` at runtime without explicit user/org `allow` or CLI/env override; an optional `locked: true` org disallow clamps per-app overrides to `false`.
- **REQ-ACC-003 (First-Select Prompt to Enable GPU Offload on Org or App):** During interactive TTY install/setup (`spm install`, `npm install`, `spm create`, or `spm config compute`) for an app/org where `gpu_configured == false`, present a first-select prompt offering `[1] Keep disabled (false) [default]`, `[2] Enable GPU offload for this app (<org>/<app>)`, `[3] Enable GPU offload for org (<org>)`, and `[4] Disallow for entire org (<org>)`; record `gpu_configured: true` and skip re-asking on subsequent runs, while keeping non-TTY/CI/`spk_stub` strictly `0 ms` non-blocking (`gpu_offload = false`).
- **REQ-ACC-004 (`spm` Compute CLI Flags, Workspace Scaffolding & Interactive Menu):** `spm` supports `--simd` / `--no-simd` (`--simd=true|false`) and `--gpu` / `--no-gpu` (`--gpu-offload=true|false`) enables on workspace/package commands, persists `compute:` settings in `package.sdn`, maps `simd == false` cleanly to `SpkSimdTier.Scalar`, and provides an interactive `spm config compute` (`simple compute menu`) menu to inspect/toggle org and per-app `simd` and `gpu_offload` settings.

---

## Option A: Minimal CLI Flag & Config-Only MVP
Implement only non-interactive CLI subcommands (`simple pkg error-report set/get`, `simple compute set/get`, `spm init --binary-type=... --error-report=... --simd=... --gpu-offload=...`, `spm deploy --yes`) and static SDN read/write, with no TUI menus, no `npm install` consent prompt, and no interactive first-select GPU offload prompt.

- **Pros:**
  - Fastest to implement and test deterministically with zero TTY mocking.
  - Zero risk of stalling scripts or package installs in automated shells.
  - Small binary footprint across all tools.
- **Cons:**
  - Misses interactive `npm install` org-vs-tool onboarding (`REQ-RER-004`) and first-select GPU offload prompt (`REQ-ACC-003`).
  - Lacks interactive menus to inspect/change org & tool error-report or `simd`/`gpu_offload` compute policies (`REQ-RER-006`, `REQ-ACC-004`).
  - Lacks npm-like guided `spm deploy` interactive menu (`REQ-SPM-003`).
- **Effort Estimate:** **S** (~2–3 days across incident/compute config, `gh` dispatcher, and CLI flags).

---

## Option B: Full Org/Tool SDN Policy + Guarded Install Hooks + TUI-Core Menus & `spm deploy` Wizard *(Recommended)*
Implement the complete feature set natively across:
1. Shared SDN policy & resolvers in `std.common.incident` / `std.nogc_sync_mut.incident` (`error_report.sdn`, defaulting to `not` with `DO_NOT_TRACK=1` guard) and `std.common.compute` / `std.nogc_sync_mut.compute` (`config.sdn` `compute:` + `compute_policy.sdn`, defaulting `simd = true`, `gpu_offload = false`).
2. Live `gh` & URL outbox dispatcher (`gh issue list/create/comment`, HTTPS webhook POST, interactive `ask` prompt) re-using `OutboxStoreV1` and `github_plan_publication_v1`.
3. Non-blocking TTY/CI-guarded `postinstall` / `spm install` consent & first-select hooks (asks org vs tool/app for error reporting and GPU offload enablement, defaults to safe off values, skips if org already configured) + `spk-installer/1` silent initialization (`error_report = not`, `simd = true`, `gpu_offload = false`).
4. Guided `tui-core` / CLI-fallback menus for `simple error-report menu`, `simple compute menu` (`spm config compute`), `spm create` / `spm init` interactive workspace builder (`binary_type`, `no-arg|args|subcommands`, `tui_core`, `error_report.support`, `simd`, `gpu_offload`), and `spm deploy` (npm-like SPM repository deploy workflow).

- **Pros:**
  - Satisfies **every** requirement (`REQ-RER-001..007`, `REQ-SPM-001..004`, and `REQ-ACC-001..004`) end to end.
  - Reuses existing `OutboxStoreV1`, `github_adapter_v1`, `secret_mask_v1`, `SpkSimdTier`, `pack_cli`, `publish_cli`, `register_cli`, and `tui-core` profile infrastructure rather than duplicating logic.
  - Keeps `tui-core` small-binary profile intact (no `Engine2D` GPU dependencies unless opted in) and excludes reporting/GPU code cleanly when `false`.
  - CI-safe (`CI=true`, non-TTY, and `--yes` skip prompts deterministically).
- **Cons:**
  - Touches multiple integration surfaces (`std`, `spk_stub`, `spm`, `pkg`, and npm `tools/*-registry`).
  - Requires interactive TTY fixture coverage as well as unit/integration specs.
- **Effort Estimate:** **M** (~6–8 days across 7 parallelizable waves).

---

## Option C: Option B + Custom Hosted Telemetry & Registry Server Daemons
Build Option B **plus** dedicated first-party hosted HTTP crash-ingestion collector service and hosted SPM package upload daemon instead of targeting GitHub Issues (`gh`), arbitrary user webhook URLs, and GitHub-PR-backed `simple_registry`.

- **Pros:**
  - Eliminates dependency on `gh` CLI authentication for end users who opt in to custom endpoints.
  - Enables centralized web dashboards and direct tarball push without PR review steps.
- **Cons:**
  - Massive infrastructure/security/ops scope (auth, TLS, rate limiting, hosting, DB migrations) out of step with `release/1.0.0`.
  - Conflicts with `simple_registry_package_distribution.md` §1 (which mandates static GitHub-PR registry admission and GitHub Releases artifact hosting first).
- **Effort Estimate:** **XL** (~3–4 weeks + server deployment infrastructure).

---

## Selection Prompt
**Which Feature Option (`Option A`, `Option B`, or `Option C`) should be finalized for implementation?** *(Recommended: Option B)*
