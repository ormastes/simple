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

---

## Option A: Minimal CLI Flag & Config-Only MVP
Implement only non-interactive CLI subcommands (`simple pkg error-report set/get`, `spm init --binary-type=... --error-report=...`, `spm deploy --yes`) and static SDN read/write, with no TUI menus and no `npm install` consent prompt.

- **Pros:**
  - Fastest to implement and test deterministically with zero TTY mocking.
  - Zero risk of stalling scripts or package installs in automated shells.
  - Small binary footprint across all tools.
- **Cons:**
  - Misses interactive `npm install` org-vs-tool onboarding (`REQ-RER-004`).
  - Lacks interactive menu to inspect/change org & tool policies (`REQ-RER-006`).
  - Lacks npm-like guided `spm deploy` interactive menu (`REQ-SPM-003`).
- **Effort Estimate:** **S** (~2–3 days across incident config, `gh` dispatcher, and CLI flags).

---

## Option B: Full Org/Tool SDN Policy + Guarded Install Hooks + TUI-Core Menus & `spm deploy` Wizard *(Recommended)*
Implement the complete feature set natively across:
1. Shared SDN policy & resolver in `std.common.incident` / `std.nogc_sync_mut.incident` (`error_report.sdn`), defaulting to `not` with `DO_NOT_TRACK=1` hard guard.
2. Live `gh` & URL outbox dispatcher (`gh issue list/create/comment`, HTTPS webhook POST, interactive `ask` prompt) re-using `OutboxStoreV1` and `github_plan_publication_v1`.
3. Non-blocking TTY/CI-guarded `postinstall` script shared by `@simple-lang/*` npm packages (asks org vs tool-only, defaults to `not`, skips if org already configured) + `spk-installer/1` silent default-`not` initialization (skipping if config already exists).
4. Guided `tui-core` / CLI-fallback menus for `simple error-report menu`, `spm create` / `spm init` interactive workspace builder (`binary_type`, `no-arg|args|subcommands`, `tui_core`, `error_report.support`), and `spm deploy` (npm-like SPM repository deploy workflow).

- **Pros:**
  - Satisfies **every** requirement (`REQ-RER-001..006` and `REQ-SPM-001..004`) end to end.
  - Reuses existing `OutboxStoreV1`, `github_adapter_v1`, `secret_mask_v1`, `pack_cli`, `publish_cli`, `register_cli`, and `tui-core` profile infrastructure rather than duplicating logic.
  - Keeps `tui-core` small-binary profile intact (no `Engine2D` GPU dependencies) and excludes reporting code cleanly when `error_report.support: false`.
  - CI-safe (`CI=true`, non-TTY, and `--yes` skip prompts deterministically).
- **Cons:**
  - Touches multiple integration surfaces (`std`, `spk_stub`, `spm`, `pkg`, and npm `tools/*-registry`).
  - Requires interactive TTY fixture coverage as well as unit/integration specs.
- **Effort Estimate:** **M** (~5–7 days across 6 parallelizable waves).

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
