# Default, Org, App & SPM SIMD and GPU Offload Compute Policy — Scenario Manual

**Status:** `AUTHORED` (unexecuted `# @tag:in-development` acceptance specification; mirror of [spm_org_app_simd_gpu_policy_acceptance_spec.spl](../../../../test/03_system/app/spm/feature/spm_org_app_simd_gpu_policy_acceptance_spec.spl))
**Source SHA-256:** `77845882a60c3c95a3189db7944d7921f51ebae16ea33200869dccf386519f7b`
**Requirements Covered:** `REQ-ACC-001`, `REQ-ACC-002`, `REQ-ACC-003`, `REQ-ACC-004`
**Plan & Design:** [remote_error_report_and_spm_deploy_plan.md](../../../03_plan/remote_error_report_and_spm_deploy_plan.md) · [remote_error_report_and_spm_deploy.md](../../../05_design/remote_error_report_and_spm_deploy.md) · [remote_error_report_and_spm_deploy_tui.md](../../../05_design/remote_error_report_and_spm_deploy_tui.md)

## Purpose

Explains how Simple and `spm` govern CPU SIMD vectorization (`simd`, default `true`) and GPU hardware offload (`gpu_offload`, default `false`) across shipped tools, global defaults (`~/.config/simple/config.sdn` `compute:` and `SpmConfig`), publisher organizations (`org_policies`), and individual applications (`app_policies` and `package.sdn`), including the interactive **first-select** GPU opt-in prompt and interactive `spm config compute` menu.

## Audience

Simple package authors, application developers, CLI/TUI/GUI users, and maintainers verifying hardware acceleration opt-in safety.

## Scope

Covers all 26 shipped binaries (`compute_policy_tools.sdn` including `caret_suite`, `simple_browser` #25, and `simple_dev_server` #26), org/app policy inheritance, locked org overrides, untrusted manifest guards, and `spm config compute` CLI/TUI flows.

## Assumptions and Preconditions

- [compute_policy_tools.sdn](../../../../config/tools/compute_policy_tools.sdn) lists all 26 shipped binaries with `simd_default: true` and `gpu_offload_default: false`.
- Non-TTY and `CI=true` environments remain non-blocking (`0 ms`).

## Primary Workflow

1. Read `config/tools/compute_policy_tools.sdn` across all 26 tools.
2. Verify org/app precedence, first-select GPU opt-in prompts, untrusted `package.sdn` guards, and `spm` CLI/menu persistence.

## Unsupported and Limitations

- Tagged `# @tag:in-development` until Wave W7 compute store/menu owners land; Scenario 1 runs directly against `compute_policy_tools.sdn`.

## Scenario Index

1. **Declares `simd` enabled and `gpu_offload` disabled by default across all 26 shipped tools (`REQ-ACC-001`)**
   - Audits [compute_policy_tools.sdn](../../../../config/tools/compute_policy_tools.sdn) to confirm all 26 shipped tools default to `simd_default: true` and `gpu_offload_default: false`, with 6 GPU-capable applications (`simple`, `caret_suite`, `cs`, `ide`, `editor`, `simple_browser`) eligible for explicit opt-in and `simple_dev_server` defaulting to `simd=true`, `gpu_offload=false`.
2. **Resolves built-in and default `config.sdn` compute settings (`REQ-ACC-001`, `REQ-ACC-004`)**
   - Verifies absent user config resolves `simd=true`, `gpu_offload=false`, `simd_tier_policy=baseline_or_host`, and setting `simd: false` in `~/.config/simple/config.sdn` maps cleanly to `SpkSimdTier.Scalar`.
3. **Prompts once to enable `gpu_offload` on org or app on first select (`REQ-ACC-003`)**
   - Presents interactive `[1] Keep disabled (false) [default]`, `[2] Enable for this app`, `[3] Enable for entire org`, and `[4] Disallow for entire org`; records `gpu_configured: true` to skip future prompts, and stays `0 ms` non-blocking (`gpu_offload=false`) in CI / non-TTY.
4. **Applies org and per-app allow/disallow precedence with locked org clamps (`REQ-ACC-002`)**
   - Allows per-app GPU enablement (`ide`) or scalar `simd: false` fallback (`tiny-ping`), while enforcing `org_locked` clamps when `org_policies.locked == true`.
5. **Blocks untrusted `package.sdn` self-escalation of `gpu_offload` (`REQ-ACC-002`, `REQ-ACC-003`)**
   - Prevents a third-party `package.sdn` declaring `gpu_offload: true` from initializing GPU drivers unless the user or org explicitly opted in (`0` GPU driver probes).
6. **Supports `spm` compute CLI flags and interactive menu (`REQ-ACC-004`)**
   - Exercises `spm create --no-simd` / `--gpu` / `--no-gpu` and interactive `spm config compute` menu persistence.
7. **Rejects invalid compute tokens, backends, and malformed SDN fail-closed (`REQ-ACC-002`, `REQ-ACC-004`)**
   - Refuses unsupported `ComputeToggleV1` values, unknown `gpu_backend` names, and malformed SDN tables without mutating user config.

## Evidence Captures

```text
protocol_text captures retained per scenario:
- canonical 26-tool compute policy catalog in config/tools/compute_policy_tools.sdn (count=26, gpu_capable=6 including caret_suite and simple_browser, plus simple_dev_server)
- resolved built-in defaults and global ~/.config/simple/config.sdn compute override output
- first-select GPU prompt transcript, org/app precedence, untrusted manifest denial, spm CLI/menu output, and fail-closed SDN error diagnostics
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/spm/feature/spm_org_app_simd_gpu_policy_acceptance_spec.spl` and inspect `~/.config/simple/compute_policy.sdn` on policy precedence mismatches.

## Generation History

- `2026-12-08`: Updated tool count to 25 (adding `simple_browser` alongside upstream `caret_suite`) and completed operator manual sections (`AUTHORED`).
- `2026-12-09`: Updated tool count to 26 (adding `simple_dev_server`) (`AUTHORED`).
