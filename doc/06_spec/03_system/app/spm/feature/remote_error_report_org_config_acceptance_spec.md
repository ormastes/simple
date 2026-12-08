# Remote Error Report Org/Tool Policy, Install Hooks & Menu — Scenario Manual

**Status:** `AUTHORED` (unexecuted `# @tag:in-development` acceptance specification; mirror of [remote_error_report_org_config_acceptance_spec.spl](../../../../test/03_system/app/spm/feature/remote_error_report_org_config_acceptance_spec.spl))
**Requirements Covered:** `REQ-RER-001`, `REQ-RER-002`, `REQ-RER-003`, `REQ-RER-004`, `REQ-RER-005`, `REQ-RER-006`, `REQ-RER-007`
**Plan & Design:** [remote_error_report_and_spm_deploy_plan.md](../../../03_plan/remote_error_report_and_spm_deploy_plan.md) · [remote_error_report_and_spm_deploy.md](../../../05_design/remote_error_report_and_spm_deploy.md)

## Overview

Explains how Simple CLI tools, `@simple-lang/*` npm packages, and `spm`-built binaries store and resolve **default-off (`not`)** remote error-reporting policies grouped by publisher organization (`org_policies`) and overridden per tool (`tool_policies`) in SDN (`~/.config/simple/error_report.sdn` and `.simple/error_report.sdn`).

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
8. **Enables `gh` error-report support across all 24 shipped tools while keeping every default set to `not` (`REQ-RER-007`)**
   - Validates [error_report_tools.sdn](../../../../config/tools/error_report_tools.sdn) lists all 24 shipped binaries (`simple`, `pkg`, `spm`, `caret`, `caret_suite`, `cs`, `smux`, `devhub`, MCP/LSP servers, T32 suite, sandbox binaries) with `support: true`, `method: gh`, `gh_repo: ormastes/simple`, and `default_way: not`.
