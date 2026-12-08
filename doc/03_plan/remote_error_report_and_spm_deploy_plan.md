# Master Plan & Feature List: Remote Error Reporting, App Workspace Builder & SPM Repo Deploy Menu

Date: 2026-12-08
Status: Planning & Acceptance Contract Authoring Complete (Pending User Selection on [Feature Options](../02_requirements/feature/remote_error_report_and_spm_deploy_options.md) & [NFR Options](../02_requirements/nfr/remote_error_report_and_spm_deploy_options.md))

---

## 1. Numbered Feature List

### F1. Org-Grouped & Tool-Scoped Error Report Configuration (`SDN`)
- **F1.1 Safe Default (`not`):** Absence of config, unconfigured org/tool, or `DO_NOT_TRACK=1` / `SIMPLE_NO_TELEMETRY=1` ALWAYS resolves to `way: not`.
- **F1.2 Dual Store Locations:**
  - User SDN: `~/.config/simple/error_report.sdn` (or `%APPDATA%\simple\error_report.sdn` / `$XDG_CONFIG_HOME/simple/error_report.sdn`).
  - Workspace / Tool SDN: `<project>/.simple/error_report.sdn` + `<project>/package.sdn` (`error_report:` section).
- **F1.3 Organizational Grouping (`org_policies`):** Settings grouped by publisher/org (`ormastes`, `simple-lang`, custom orgs): `default_way`, `method`, `level`, `gh_repo`, `url`, `configured`.
- **F1.4 Per-Tool Override (`tool_policies`):** Each tool (`caret`, `cs`, `smux`, `spm`, `simple_mcp_server`, user tools) can specify `way` (`not | ask | always | inherit`), `method`, `level`, `gh_repo`, `url`.
- **F1.5 Enumerated Dimensions:**
  - `way`: `not`, `ask`, `always`, `inherit`
  - `method`: `gh`, `http`, `spool`
  - `level`: `severe` (alias `critical`), `error`, `warn`, `info`
  - `url` (custom HTTPS webhook/ingest endpoint for `http`) and `gh_repo` (`owner/repo` slug for `gh`).
- **F1.6 All-23-Tools `gh` Error-Report Rollout (`config/tools/error_report_tools.sdn`):**
  - Registers all 23 shipped binaries (`simple`, `pkg`, `spm`, `simple_interpreter`, `simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`, `serial_mcp`, `sj`, `cmm_lsp`, `t32_mcp`, `t32_lsp_mcp`, `t32_cli`, `caret`, `cs`, `smux`, `ide`, `editor`, `svim`, `devhub`, `macos_sandbox_worker`, `macos_sandbox_host`) with `support: true`, `method: gh`, `org: ormastes`, `gh_repo: ormastes/simple`, `level: severe`, and **`default_way: not`**.
  - Shared boundary wrapper `run_with_tool_error_report_guard_v1` respects `stdio_protocol: true` on MCP/LSP servers by queueing `ask` reports to `.simple/outbox` for interactive menu review instead of emitting prompts on JSON-RPC `stdout`.

### F2. Outbound GitHub (`gh`) & URL Dispatcher
- **F2.1 Live `gh` Adapter (`ErrorReportDispatcherV1`):** Bridges existing `OutboxStoreV1` + `github_plan_publication_v1` to `gh issue list --search "<!-- simple-idempotency-key:<key> -->"` + `gh issue create` / `gh issue comment` via `std.nogc_sync_mut.io.process_ops`.
- **F2.2 Custom URL Adapter (`method: http`):** Dispatches bounded, `secret_mask_v1`-redacted JSON/SDN incident payloads to configured `https://` `url` (rejects unencrypted `http://` outside localhost fixtures).
- **F2.3 Interactive `ask` Confirmation & Preview:** Prompts interactively on TTY with redacted title, body summary, target (`gh_repo` or `url`), and `Confirm? [y/N]`; defaults to `N` in CI / non-TTY.
- **F2.4 Level Threshold Filter:** Emits only when incident severity meets configured `level` (e.g. `severe` only reports `Critical`; `warn` reports `Critical`, `High`, `Medium`).

### F3. Install Consent Onboarding & Interactive Policy Menu
- **F3.1 `npm install` Consent Hook (`tools/npm-shared/error_report_postinstall.js`):**
  - Checks if `org` already has an entry in user `error_report.sdn` — if configured, **skips asking** silently.
  - Checks TTY (`process.stdin.isTTY && process.stdout.isTTY`) and CI env (`!process.env.CI`) — if non-TTY or CI, writes/keeps default `not` without blocking.
  - Interactively asks choice: `[1] Not allowed (default)`, `[2] Allow for this tool only`, `[3] Allow for entire org (<org>)`, plus `way` (`ask`/`always`), `method`, `level`, `url`/`gh_repo` when opted in.
- **F3.2 `simple` Self-Install Initialization (`src/app/spk_stub/main.spl` + installer scripts):**
  - If user `error_report.sdn` does not exist (or lacks `self_installed` / default marker), initializes config with `default_way: not` for org `ormastes` silently.
  - **Never asks** interactively if config is already set or during `--unattended` / `--yes`.
- **F3.3 Interactive Change Menu (`simple error-report menu` / `spm config error-report`):**
  - Guided `tui-core`-compatible menu to view effective config, switch org defaults, override individual tools, preview a redacted `gh` draft (`--dry-run`), and reset to `not`.

### F4. App Workspace Builder (`spm init` / `spm create`)
- **F4.1 Binary Type Selection (`binary_type`):** `cli | tui | gui | service | lib | plugin`.
- **F4.2 Argument Mode Selection (`arg_mode`):** `no-arg` (minimal zero-arg parse footprint), `args` (positional/flag args), `subcommands` (multi-verb dispatch).
- **F4.3 UI Core Profile (`tui_core: bool`):** Selects lightweight `tui-core` (`ui_tier: core`, no GPU/`Engine2D` dependency) vs `tui-heavy` / `gui-core` / `gui-heavy` / headless.
- **F4.4 Error Report Support Toggle (`error_report.support: true | false`):**
  - Prompts/accepts `--error-report=true|false`, `--error-report-org=<org>`, `--error-report-way=not|ask|always`, `--error-report-method=gh|http|spool`, `--error-report-level=severe|error|warn|info`, `--error-report-url=<url>`.
  - Scaffolds `package.sdn` (`app_profile:`, `build_hints:`, `error_report:`) and tailored `src/main.spl` (`use std.nogc_sync_mut.incident...` wired ONLY when `error_report.support: true`; `0` incident imports when `false`).

### F5. NPM-Like `spm deploy` Repository Menu
- **F5.1 Guided Deploy Menu (`spm deploy` / `spm publish --menu`):**
  1. Inspect `package.sdn` (requires `@scope/name`, SemVer version, license, valid entrypoint).
  2. Check registry auth (`SPM_TOKEN` / `gh auth status` / `spm login` link).
  3. Select version bump or keep current (`patch | minor | major | keep`).
  4. Select target platform / artifact kind (`library | application | executable`) and build/pack `.spk` + `.sha256` sidecar (`pack_cli`).
  5. Run fail-closed local preflight validation (`preflight_local_package_publication`).
  6. Verify or prepare `@scope/name` registration (`register_cli` / `github_registration`).
  7. Upload immutable GitHub Release asset + invoke `publish --prepare-submission` PR bundle for `simple_registry`, or stop at `--dry-run`.

### F6. Org, App, Default & `spm` Compute Policy (`simd` & `gpu_offload`)
- **F6.1 Safe Defaults (`simd: true`, `gpu_offload: false`):** Built-in policy, `~/.config/simple/config.sdn` (`compute:` mapping), `SpmConfig`, [compute_policy_tools.sdn](../../config/tools/compute_policy_tools.sdn) (all 23 shipped tools), and generated `package.sdn` default `simd` to `true` and `gpu_offload` to `false`.
- **F6.2 Org & Per-App Allow/Disallow Hierarchy (`~/.config/simple/compute_policy.sdn`):** Both `org` and individual `app` scopes can set `simd` (`allow | disallow | inherit`) and `gpu_offload` (`allow | disallow | inherit`). Untrusted `package.sdn` manifests cannot escalate `gpu_offload` without user/org `allow`; optional `locked: true` org disallows clamp child apps to `false`.
- **F6.3 First-Select GPU Prompt & Skip-If-Configured:** On interactive TTY install/setup (`spm install`, `npm install`, `spm create`, `spm config compute`) for unconfigured orgs/apps (`gpu_configured == false`), prompts once to keep `false` [default], enable GPU for app, enable GPU for org, or disallow for org, then skips re-asking afterward. Non-TTY/CI/`spk_stub` stays `0 ms` non-blocking.
- **F6.4 `spm` CLI Enables & Interactive Compute Menu:** `spm` accepts `--simd`/`--no-simd` and `--gpu`/`--no-gpu` (`--gpu-offload=...`), persists `compute:` settings in `package.sdn`, maps `simd == false` to `SpkSimdTier.Scalar`, and provides `spm config compute` (`simple compute menu`).

### F7. SPM Beta / RC Prerelease Search & Download Policy (Default Not Search or Download)
- **F7.1 Default Off (`Disallow`):** Absent config or explicit CLI flag, both **search** (`spm search`, `pkg search`, `pkg tools list`) and **download/install** (`spm install`, `pkg tools install`, `pkg install @org/pkg@ver`, `resolver`) exclude and refuse beta/rc/alpha prereleases (`1.0.0-rc.1`, `1.0.0-beta.2`, `tools-*-rc.*`, GitHub `prerelease: true`).
- **F7.2 SemVer Channel Classification:** Prefixed `rc-*` tags and SemVer identifiers containing `-<prerelease>` before `+` classify as `BetaRc`; pure SemVer and `+build` metadata alone (`1.2.3+20261208`) remain `Stable`.
- **F7.3 Org, Package, Project & CLI/Env Precedence:** Managed via canonical `spm_prerelease_policy.sdn` (`org_policies`, `package_policies`, `lock_state: locked|unlocked`) + `spm config prerelease <status|set|reset|menu>`, overridable per invocation with `--beta` / `--rc` / `--prerelease` or `--no-prerelease`. Untrusted `package.sdn` cannot escalate to `Allow`.

---

## 2. Implementation Waves (W1–W8)

| Wave | Scope | Primary Modules | Prerequisites | Verification Gate |
|---|---|---|---|---|
| **W1** | Org/Tool Error-Report SDN Config & Precedence Resolver | `src/lib/common/incident/error_report_policy_v1.spl`, `src/lib/nogc_sync_mut/incident/error_report_store_v1.spl` | Selected requirements | Unit spec for precedence, default `not`, `DO_NOT_TRACK=1`, atomic SDN round-trip |
| **W2** | Live `gh` & URL Dispatcher + Interactive `ask` Prompt | `src/lib/nogc_sync_mut/incident/error_report_dispatcher_v1.spl`, `src/lib/nogc_sync_mut/incident/github_transport_v1.spl` | W1 | Mock `gh` CLI idempotency/create/comment + fail-closed HTTPS check |
| **W3** | `simple error-report menu`, CLI & All-23-Tools `gh` Guard (`W3b`) | `src/app/pkg/error_report_cli.spl`, `src/app/spm/cmd_config.spl`, `config/tools/error_report_tools.sdn`, 23 tool entrypoints (`run_with_tool_error_report_guard_v1`) | W1, W2 | Interactive menu + CLI `get/set/preview/reset` + all 23 tools catalog & stdio-safe guard specs |
| **W4** | `simple` Self-Install & `npm install` Consent Hooks | `src/app/spk_stub/main.spl`, `tools/npm-shared/error_report_postinstall.js`, `tools/*-registry/package.json` | W1 | `node` TTY/CI + already-configured skip tests; `spk_stub` idempotent config init tests |
| **W5** | App Workspace Specifier (`spm init` / `spm create`) | `src/app/spm/manifest.spl`, `src/app/spm/cmd_init.spl` | W1 (optional integration) | Workspace creation matrix across `no-arg`, `args`, `tui-core`, `error_report=false|true` |
| **W6** | Interactive `spm deploy` Repository Menu + Acceptance GREEN | `src/app/spm/cmd_deploy.spl`, `src/app/spm/main.spl`, `src/app/pkg/publish_cli.spl` | W1–W5 | Error-report & workspace acceptance specs turn GREEN (remove `# @tag:in-development`) + docgen mirrors regenerated |
| **W7** | Default/Org/App & `spm` SIMD + GPU Offload Policy, First-Select Prompt & Menu | `src/lib/common/compute/compute_policy_v1.spl`, `src/lib/nogc_sync_mut/compute/compute_policy_store_v1.spl`, `src/app/spm/{config,manifest,cmd_init,cmd_install,cmd_config}.spl`, `config/tools/compute_policy_tools.sdn` | W1 | Compute policy SSpec turns GREEN (23-tool catalog, `simd=true`/`gpu_offload=false` defaults, first-select org/app GPU prompt, `SpkSimdTier.Scalar` fallback) |
| **W8** | **SPM Beta / RC Prerelease Search & Download Gating (Default Disabled)** | `src/app/spm/{prerelease_policy,prerelease_policy_store,config,manifest,cmd_search,cmd_install,registry_client,resolver,main}.spl`, `src/app/pkg/{tools_gh,tools_gh_cli,registry_search,registry_search_cli,registry_install_cli,main}.spl` | Implemented | Unit specs (`tools_gh_spec.spl`) + GREEN SSpec (`spm_prerelease_beta_rc_policy_acceptance_spec.spl`) + live `spm.exe` verification |
