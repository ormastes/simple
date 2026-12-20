# System Test Plan: Remote Error Reporting, App Workspaces & SPM Deploy Menu

Date: 2026-12-08
Related Master Plan: [remote_error_report_and_spm_deploy_plan.md](../remote_error_report_and_spm_deploy_plan.md)
Architecture: [remote_error_report_and_spm_deploy.md](../../04_architecture/remote_error_report_and_spm_deploy.md)

## 1. Executable System Specs & Generated Manual Mirrors

| Spec File | Manual Mirror (`doc/06_spec`, Markdown-only) | Requirements Covered | Status |
|---|---|---|---|
| [remote_error_report_org_config_acceptance_spec.spl](../../../test/03_system/app/spm/feature/remote_error_report_org_config_acceptance_spec.spl) | [remote_error_report_org_config_acceptance_spec.md](../../06_spec/03_system/app/spm/feature/remote_error_report_org_config_acceptance_spec.md) | `REQ-RER-001` .. `REQ-RER-007` | `# @tag:in-development` (authored; `REQ-RER-007` catalog check executable against `config/tools/error_report_tools.sdn`) |
| [spm_workspace_and_repo_deploy_menu_acceptance_spec.spl](../../../test/03_system/app/spm/feature/spm_workspace_and_repo_deploy_menu_acceptance_spec.spl) | [spm_workspace_and_repo_deploy_menu_acceptance_spec.md](../../06_spec/03_system/app/spm/feature/spm_workspace_and_repo_deploy_menu_acceptance_spec.md) | `REQ-SPM-001` .. `REQ-SPM-004`, `REQ-ACC-004` | `# @tag:in-development` (authored, pre-implementation) |
| [spm_org_app_simd_gpu_policy_acceptance_spec.spl](../../../test/03_system/app/spm/feature/spm_org_app_simd_gpu_policy_acceptance_spec.spl) | [spm_org_app_simd_gpu_policy_acceptance_spec.md](../../06_spec/03_system/app/spm/feature/spm_org_app_simd_gpu_policy_acceptance_spec.md) | `REQ-ACC-001` .. `REQ-ACC-004` | `# @tag:in-development` (authored; `REQ-ACC-001` catalog check executable against `config/tools/compute_policy_tools.sdn`) |

## 2. Requirement Traceability & Oracle Matrix

| REQ ID | Scenario Summary | Primary Positive Oracle | Adverse / Boundary / Rejection Oracle | Typed Capture Evidence |
|---|---|---|---|---|
| `REQ-RER-001` | Default `not` & user/tool SDN persistence | Empty/absent config resolves `way == "not"`, `network_calls == 0` | `DO_NOT_TRACK=1` overrides even `always` back to `not` | `# @capture(exec)`, `# @capture(artifact)` |
| `REQ-RER-002` | Org grouping & tool override inheritance | Org policy (`org: "ormastes"`) applies across tools unless tool (`tool: "caret"`) overrides `way`, `method`, `level`, or `url` | Invalid `way`, `method`, `level`, or plain `http://` remote URL rejected fail-closed | `# @capture(exec)`, `# @capture(artifact)` |
| `REQ-RER-003` | Live `gh`/URL dispatch & `ask` preview | Existing `github_plan_publication_v1` produces masked `CreateNew`/`DryRunPreview` draft; live sender links existing `idempotency_key` before create | Secret token (`ghp_...`) redacted; `VerifiedClosed` without `regression_test_id` blocked | `# @capture(exec)`, `# @capture(text)` |
| `REQ-RER-004` | `npm install` org-vs-tool consent & skip | TTY prompt offers `[1] Not (default)`, `[2] Tool only`, `[3] Org (<org>)`; writes SDN for chosen scope | Already-configured org **skips prompting**; non-TTY/CI stays `not` in 0 ms | `# @capture(exec)` |
| `REQ-RER-005` | `simple` self-installer default `not` init | Unconfigured user dir gets `~/.config/simple/error_report.sdn` with `default_way: not` | Existing configured file is preserved byte-identical without prompt | `# @capture(exec)`, `# @capture(artifact)` |
| `REQ-RER-006` | Interactive menu to view/edit org & tool policies | Menu navigation updates org `way`/`method`/`level`/`url` cleanly and prints effective table | Cancelling menu leaves existing SDN untouched | `# @capture(exec)` |
| `REQ-RER-007` | All 23 shipped tools enabled for `gh` error report, default `not` | `config/tools/error_report_tools.sdn` lists all 23 tools with `support=true`, `method=gh`, `default_way=not`; `stdio_protocol=true` queues `ask` without stdout prompt | Tool entry without opt-in resolves `way == not`; stdio server in `ask` never prints TTY prompt to JSON-RPC `stdout` | `# @capture(artifact)` |
| `REQ-SPM-001` | App workspace binary type, arg mode, `tui_core`, `error_report` | `spm create` writes `package.sdn` + tailored `src/main.spl` for `no-arg`, `args`, `tui-core`, and `error_report: true|false` | Unknown `binary_type` or `arg_mode` rejected with non-zero exit and no partial files | `# @capture(exec)`, `# @capture(artifact)` |
| `REQ-SPM-002` | Opt-out `error_report.support: false` hygiene | Generated `src/main.spl` and `package.sdn` omit incident/gh imports when `error_report.support: false` | Minimal `exit`/`no-arg` binary preserves `startup_extensions: false` | `# @capture(artifact)` |
| `REQ-SPM-003` | `spm deploy` npm-like SPM repo menu | Guided flow validates manifest, packs `.spk` + `.sha256`, passes `preflight`, verifies/prepares registration & PR submission | Interrupting or selecting `--dry-run` stops before remote release/PR mutation | `# @capture(exec)`, `# @capture(artifact)` |
| `REQ-SPM-004` | Fail-closed deploy rejections | Unscoped package name (`greeting`), tampered `.sha256` sidecar, or missing `--registry-binding` fails closed | Rejected state does not emit `status: prepared` or call `gh release` | `# @capture(exec)` |
| `REQ-ACC-001` | Default `simd: true`, `gpu_offload: false` across catalog & default config | All 23 tools in `compute_policy_tools.sdn`, `config.sdn` `compute:`, and `SpmConfig` resolve `simd=true`, `gpu_offload=false` | Disabling `simd` globally maps cleanly to `SpkSimdTier.Scalar` with `0` GPU driver probes | `# @capture(artifact)`, `# @capture(exec)` |
| `REQ-ACC-002` | Org & per-app allow/disallow precedence & untrusted manifest safety | Per-app overrides org (`ide` enables GPU while org disallows; `tiny-ping` disables `simd`) unless org `locked=true` clamps child apps | Untrusted `package.sdn` (`gpu_offload: true`) never escalates runtime `gpu_offload` without user/org `allow` | `# @capture(exec)`, `# @capture(artifact)` |
| `REQ-ACC-003` | First-select prompt to enable GPU offload on org or app | TTY first-select prompt offers `[1] Keep disabled (false) [default]`, `[2] Enable app`, `[3] Enable org`, `[4] Disallow org`; sets `gpu_configured=true` | Once `gpu_configured=true` or non-TTY/CI, prompt is skipped (`0 ms`, `gpu_offload=false`) | `# @capture(exec)` |
| `REQ-ACC-004` | `spm` `--simd`/`--no-simd`, `--gpu`/`--no-gpu`, workspace `compute:` & menu | `spm create` / `spm config compute` toggles org & per-app `simd` and `gpu_offload` in `package.sdn` & SDN store | Invalid `simd`/`gpu_offload` values, unknown backends, and corrupt SDN fail closed without mutating config | `# @capture(exec)`, `# @capture(artifact)` |

## 3. Built-In Matcher & Scorer Compliance Policy
- All specs use built-in SSpec matchers only (`to_equal`, `to_be`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`).
- Numeric assertions carry explicit `# oracle: <section>` annotations.
- `doc/06_spec/` contains Markdown scenario manuals ONLY (`find doc/06_spec -name '*_spec.spl' | wc -l == 0`).
