# SPM App Workspace Builder & NPM-Like Repository Deploy Menu — Scenario Manual

**Status:** `AUTHORED` (unexecuted `# @tag:in-development` acceptance specification; mirror of [spm_workspace_and_repo_deploy_menu_acceptance_spec.spl](../../../../test/03_system/app/spm/feature/spm_workspace_and_repo_deploy_menu_acceptance_spec.spl))
**Requirements Covered:** `REQ-SPM-001`, `REQ-SPM-002`, `REQ-SPM-003`, `REQ-SPM-004`, `REQ-ACC-004`
**Plan & Design:** [remote_error_report_and_spm_deploy_plan.md](../../../03_plan/remote_error_report_and_spm_deploy_plan.md) · [remote_error_report_and_spm_deploy_tui.md](../../../05_design/remote_error_report_and_spm_deploy_tui.md)

## Overview

Describes how package authors use `spm create` / `spm init` to specify target **binary types** (`cli`, `tui`, `gui`, `service`, `lib`, `plugin`), **argument modes** (`no-arg`, `args`, `subcommands`), **TUI Core** usage (`tui-core`), and explicit **error-reporting support** (`error_report.support: false|true`), followed by the npm-style `spm deploy` interactive menu to pack, validate, register, and prepare a registry submission.

## Scenario Index

1. **Scaffolds minimal `no-arg` CLI workspace with error reporting opted out (`REQ-SPM-001`, `REQ-SPM-002`, `REQ-ACC-004`)**
   - Generates `package.sdn` (`binary_type: "cli"`, `arg_mode: "no-arg"`, `startup_extensions: false`, `error_report.support: false`, `compute.simd: true`, `compute.gpu_offload: false`) and minimal `src/main.spl` containing zero incident/remote-report imports.
2. **Scaffolds a `tui-core` arg-accepting workspace with opt-in error report support (`REQ-SPM-001`)**
   - Generates `tui-core` manifest hints (`ui_tier: core`, `tui_core: true`, `arg_mode: "args"`) and `error_report` block still defaulting to `way: not`.
3. **Guides authors through `spm deploy` menu to pack, verify, register, and prepare submission (`REQ-SPM-003`)**
   - Executes guided npm-like deploy flow: SemVer bump -> `.spk` + `.sha256` pack -> `preflight_local_package_publication` -> registration check -> dry-run submission proposal.
4. **Rejects unscoped packages, invalid binary types, and tampered checksums fail-closed (`REQ-SPM-001`, `REQ-SPM-004`)**
   - Refuses unsupported `binary_type`, unscoped deploy identifiers, and tampered `.sha256` sidecars without publishing or submitting.
