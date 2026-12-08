# Agent Task Breakdown: Remote Error Reporting, App Workspaces & SPM Deploy Menu

Date: 2026-12-08
Master Plan: [remote_error_report_and_spm_deploy_plan.md](../remote_error_report_and_spm_deploy_plan.md)

## Ownership & Review Structure
- **Coordinator / Primary Architect & Final Reviewer:** Gemini 4 Carbon (High)
- **Sidecar Lanes:** `N/A` for this planning/research/SSpec-authoring pass. After user option selection, implementation Waves **W1–W7** may fan out across parallel isolated worktrees targeting the frozen interface contracts below, with all diffs verified against [remote_error_report_org_config_acceptance_spec.spl](../../../test/03_system/app/spm/feature/remote_error_report_org_config_acceptance_spec.spl), [spm_workspace_and_repo_deploy_menu_acceptance_spec.spl](../../../test/03_system/app/spm/feature/spm_workspace_and_repo_deploy_menu_acceptance_spec.spl), and [spm_org_app_simd_gpu_policy_acceptance_spec.spl](../../../test/03_system/app/spm/feature/spm_org_app_simd_gpu_policy_acceptance_spec.spl) and accepted by the primary reviewer.
- **Merge Owner:** PR-only merge to `release/1.0.0` (verified clean diff, zero P0/P1 findings, all SSpec & guard checks PASS).

---

## Frozen Interface Contracts & Shared Helper Names (SSpec Target API)

All Wave W1–W6 workers MUST target these exact module paths and symbol signatures:

### 1. Config & Policy (`src/lib/common/incident/error_report_policy_v1.spl`, `src/lib/nogc_sync_mut/incident/error_report_store_v1.spl`)
- `enum ErrorReportWayV1`: `Not`, `Ask`, `Always`, `Inherit`
- `enum ErrorReportMethodV1`: `GitHub`, `HttpUrl`, `SpoolOnly`
- `enum ErrorReportLevelV1`: `Severe`, `Error`, `Warn`, `Info`
- `struct OrgErrorReportPolicyV1`: `org`, `default_way`, `method`, `level`, `gh_repo`, `url`, `configured`
- `struct ToolErrorReportPolicyV1`: `org`, `tool`, `way`, `method`, `level`, `gh_repo`, `url`
- `struct EffectiveErrorReportPolicyV1`: `org`, `tool`, `way`, `method`, `level`, `gh_repo`, `url`, `source`
- Functions: `resolve_effective_error_report_policy_v1`, `parse_error_report_sdn_v1`, `encode_error_report_sdn_v1`, `load_error_report_config_v1`, `save_error_report_config_v1`, `bootstrap_simple_self_install_config_v1`

### 2. Outbound `gh` & URL Dispatcher (`src/lib/nogc_sync_mut/incident/error_report_dispatcher_v1.spl`)
- `dispatch_error_report_v1(policy, input, outbox_dir, gh_cli, interactive_confirm)` -> checks `way != Not`, `DO_NOT_TRACK != "1"`, severity >= `level`, masks via `secret_mask_v1`, calls `github_plan_publication_v1` for `gh` or bounded `curl` HTTPS POST for `http`, records `OutboxStoreV1` transitions.
- `run_with_tool_error_report_guard_v1(org, tool, stdio_protocol, main_fn)` -> loads user/project SDN + `config/tools/error_report_tools.sdn`, runs `main_fn`, and on critical failure applies resolved `way` (`Not` = no-op; `Ask` + `stdio_protocol` = queue outbox only).

### 3. CLI / Menu & Installers (`src/app/pkg/error_report_cli.spl`, `src/app/spm/cmd_deploy.spl`, `src/app/spm/cmd_init.spl`, `tools/npm-shared/error_report_postinstall.js`)
- `run_error_report_menu_command(args, user_config_path, project_dir)`
- `run_spm_workspace_create(config, binary_type, arg_mode, tui_core, error_report_support, ...)`
- `run_spm_deploy_menu_command(args, project_dir)`

### 4. Compute Policy (`src/lib/common/compute/compute_policy_v1.spl`, `src/lib/nogc_sync_mut/compute/compute_policy_store_v1.spl`)
- `enum ComputeToggleV1`: `Allow`, `Disallow`, `Inherit`
- `struct DefaultComputeConfigV1`: `simd`, `gpu_offload`, `gpu_backend`
- `struct OrgComputePolicyV1`: `org`, `simd`, `gpu_offload`, `locked`, `gpu_configured`
- `struct AppComputePolicyV1`: `org`, `app`, `simd`, `gpu_offload`, `gpu_backend`, `gpu_configured`
- `struct EffectiveComputePolicyV1`: `org`, `app`, `simd`, `gpu_offload`, `gpu_backend`, `simd_tier_policy`, `prompt_needed`, `source`
- Functions: `resolve_effective_compute_policy_v1`, `parse_compute_policy_sdn_v1`, `encode_compute_policy_sdn_v1`, `load_compute_policy_v1`, `save_compute_policy_v1`, `prompt_gpu_offload_first_select_v1`, `run_compute_policy_menu_command`

### 5. Manual-Facing SSpec `step("...")` Helpers
1. **Remote Error Report Spec (`remote_error_report_org_config_acceptance_spec.spl`):**
   - `inspect_error_report_default_policy`
   - `inspect_shipped_tools_gh_catalog`
   - `configure_org_and_tool_error_report_policy`
   - `run_npm_install_consent_hook`
   - `run_simple_self_install_config_init`
   - `open_error_report_policy_menu`
   - `dispatch_redacted_github_report_preview`
2. **Workspace & Deploy Menu Spec (`spm_workspace_and_repo_deploy_menu_acceptance_spec.spl`):**
   - `create_spm_app_workspace`
   - `inspect_workspace_build_and_report_wiring`
   - `launch_spm_repo_deploy_menu`
   - `attempt_invalid_repo_deploy`
3. **Org, App & SPM Compute Policy Spec (`spm_org_app_simd_gpu_policy_acceptance_spec.spl`):**
   - `inspect_shipped_compute_catalog`
   - `inspect_default_compute_policy`
   - `run_first_select_gpu_prompt`
   - `configure_org_and_app_compute_policy`
   - `evaluate_untrusted_manifest_compute_policy`
   - `run_spm_compute_cli_or_menu`
   - `reject_invalid_compute_policy_input`

All placeholder helpers MUST fail fast via `fail("unimplemented acceptance contract: ...")` until the corresponding implementation wave lands.

---

## Wave Task Table

| Task ID | Wave | Owner Scope | Target Files | Acceptance REQ IDs |
|---|---|---|---|---|
| `RER-W1` | W1 | Pure SDN policy model + locked user/tool SDN store | `src/lib/common/incident/error_report_policy_v1.spl`, `src/lib/nogc_sync_mut/incident/error_report_store_v1.spl` | `REQ-RER-001`, `REQ-RER-002` |
| `RER-W2` | W2 | Live `gh`/URL outbox sender + `ask` preview | `src/lib/nogc_sync_mut/incident/error_report_dispatcher_v1.spl` | `REQ-RER-003` |
| `RER-W3` | W3 | `simple error-report menu` + `spm config error-report` | `src/app/pkg/error_report_cli.spl`, `src/app/spm/cmd_config.spl` | `REQ-RER-006` |
| `RER-W3B` | W3 | Wire all 23 shipped tools to `run_with_tool_error_report_guard_v1` (default `not`, `gh`) | `config/tools/error_report_tools.sdn`, all 23 tool `main.spl` files | `REQ-RER-007` |
| `RER-W4` | W4 | `npm install` hook + `spk_stub` silent `not` bootstrap | `tools/npm-shared/error_report_postinstall.js`, `tools/*-registry/package.json`, `src/app/spk_stub/main.spl` | `REQ-RER-004`, `REQ-RER-005` |
| `SPM-W5` | W5 | Workspace builder (`binary_type`, `arg_mode`, `tui_core`, `error_report`) | `src/app/spm/manifest.spl`, `src/app/spm/cmd_init.spl` | `REQ-SPM-001`, `REQ-SPM-002` |
| `SPM-W6` | W6 | Interactive `spm deploy` SPM repo menu & final acceptance turn-on | `src/app/spm/cmd_deploy.spl`, `src/app/spm/main.spl`, both SSpec files | `REQ-SPM-003`, `REQ-SPM-004` |
| `ACC-W7` | W7 | Default, Org & Per-App `simd`/`gpu_offload` policy, first-select GPU prompt, `spm` flags & menu | `src/lib/common/compute/compute_policy_v1.spl`, `src/lib/nogc_sync_mut/compute/compute_policy_store_v1.spl`, `src/app/spm/{config,manifest,cmd_init,cmd_install,cmd_config}.spl`, `config/tools/compute_policy_tools.sdn` | `REQ-ACC-001`, `REQ-ACC-002`, `REQ-ACC-003`, `REQ-ACC-004` |
