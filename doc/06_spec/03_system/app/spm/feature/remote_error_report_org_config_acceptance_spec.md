# Remote Error Report Org/Tool Policy, Install Hooks & Menu — Scenario Manual

**Status:** `AUTHORED` (unexecuted `# @tag:in-development` acceptance specification; mirror of [remote_error_report_org_config_acceptance_spec.spl](../../../../test/03_system/app/spm/feature/remote_error_report_org_config_acceptance_spec.spl))
**Source SHA-256:** `e63f9ec13751e46daecbf682db317e869985b511d45dc02cb9c8da72150ab1e2`
**Requirements Covered:** `REQ-RER-001`, `REQ-RER-002`, `REQ-RER-003`, `REQ-RER-004`, `REQ-RER-005`, `REQ-RER-006`, `REQ-RER-007`
**Plan & Design:** [remote_error_report_and_spm_deploy_plan.md](../../../03_plan/remote_error_report_and_spm_deploy_plan.md) · [remote_error_report_and_spm_deploy.md](../../../05_design/remote_error_report_and_spm_deploy.md)

## Purpose

Explains how Simple CLI tools, `@simple-lang/*` npm packages, and `spm`-built binaries store and resolve **default-off (`not`)** remote error-reporting policies grouped by publisher organization (`org_policies`) and overridden per tool (`tool_policies`) in SDN (`~/.config/simple/error_report.sdn` and `.simple/error_report.sdn`).

## Audience

Simple CLI users, org maintainers, package authors, and QA engineers verifying privacy-first remote reporting contracts.

## Scope

Covers all 26 shipped tools (`error_report_tools.sdn` including `caret_suite`, `simple_browser` #25, and `simple_dev_server` #26), org/tool SDN inheritance, secret redaction, `npm install` consent hooks, `DO_NOT_TRACK`, and interactive policy menus.

## Assumptions and Preconditions

- [error_report_tools.sdn](../../../../config/tools/error_report_tools.sdn) lists all 26 shipped binaries with `default_way: not`.
- Non-TTY / `CI=true` environments stay non-blocking and default to `not`.

## Primary Workflow

1. Resolve default `not` policy with zero outbound calls.
2. Validate org/tool overrides, redacted GitHub dry-run drafts, `DO_NOT_TRACK` enforcement, and 26-tool catalog parity.

## Unsupported and Limitations

- Tagged `# @tag:in-development` for store/menu integration; Scenario 3 and Scenario 8 execute against `github_adapter_v1` and `error_report_tools.sdn`.

## Scenario Index

1. **Defaults error reporting to `not` across all orgs and tools when unconfigured (`REQ-RER-001`)**
   - Resolves policy without existing SDN config and confirms `way=not`, `network_calls=0`.
2. **Inherits org-grouped SDN settings and applies per-tool overrides (`REQ-RER-002`)**
   - Sets org `ormastes` default (`way=ask`, `method=gh`, `level=severe`) and overrides `simple_mcp_server` (`way=always`, `method=http`, `level=warn`, custom `https://` URL); `caret` inherits org defaults.
3. **Produces a secret-redacted GitHub issue draft when dry-run enabled (`REQ-RER-003`)**
   - Drives existing `github_adapter_v1::github_plan_publication_v1`: confirms default `Disabled` policy blocks outbound publication, and `DryRun` produces an idempotency-keyed, secret-masked draft preview (`ghp_...` scrubbed).
4. **Prompts during interactive `npm install` for org vs tool choice and skips if org set (`REQ-RER-004`)**
   - Offers `[1] Not`, `[2] This tool only`, `[3] Org (<org>)` on interactive TTY; skips prompt cleanly when the org is already present in `~/.config/simple/error_report.sdn`.
5. **Initializes `simple` self-install user SDN to `not` without re-asking (`REQ-RER-005`)**
   - Fresh `spk-installer/1` install seeds `~/.config/simple/error_report.sdn` with `default_way: not` silently; repeat runs preserve existing user preferences untouched.
6. **Updates org and tool policy through the interactive settings menu (`REQ-RER-006`)**
   - `simple error-report menu` edits org defaults and per-tool overrides and persists canonically locked SDN.
7. **Rejects invalid reporting policies, plain `http://` URLs, and `DO_NOT_TRACK` overrides (`REQ-RER-001`, `REQ-RER-002`)**
   - Fail-closed rejection of unknown `way`/`method`/`level`, non-HTTPS remote URLs, and forced `way=not` whenever `DO_NOT_TRACK=1`.
8. **Enables `gh` error-report support across all 26 shipped tools while keeping every default set to `not` (`REQ-RER-007`)**
   - Validates [error_report_tools.sdn](../../../../config/tools/error_report_tools.sdn) lists all 26 shipped binaries (`simple`, `pkg`, `spm`, `caret`, `caret_suite`, `cs`, `smux`, `devhub`, `simple_browser`, `simple_dev_server`, MCP/LSP servers, T32 suite, sandbox binaries) with `support: true`, `method: gh`, `gh_repo: ormastes/simple`, and `default_way: not`.

## Evidence Captures

```text
protocol_text captures retained per scenario:
- config/tools/error_report_tools.sdn all-tools gh catalog (26 tools including caret_suite, simple_browser, and simple_dev_server, all_gh=true, all_default_not=true)
- default not policy resolution, org/tool SDN inheritance, redacted GitHub draft preview, npm/self-install hook transcripts, menu save summary, and fail-closed HTTP/DNT rejections
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/03_system/app/spm/feature/remote_error_report_org_config_acceptance_spec.spl` and inspect `~/.config/simple/error_report.sdn` / `.simple/error_report.sdn` on mismatch.

## Generation History

- `2026-12-08`: Updated tool count to 25 (adding `simple_browser` alongside upstream `caret_suite`) and completed operator manual sections (`AUTHORED`).
- `2026-12-09`: Updated tool count to 26 (adding `simple_dev_server`) (`AUTHORED`).
