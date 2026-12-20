# Architecture: Remote Error Reporting (Org/Tool SDN), App Workspaces & SPM Deploy Menu

Date: 2026-12-08
Baseline: [simple_registry_package_distribution.md](infra/simple_registry_package_distribution.md), [execution_optimization_long_run_reliability_bug_prevention_2026-12-02.md](../03_plan/compiler/optimization/execution_optimization_long_run_reliability_bug_prevention_2026-12-02.md)

## 1. Architectural Overview & MDSOC+ Boundaries

To keep pure runtime components testable without host I/O while supporting cross-tool SDN policy, `gh` / webhook dispatch, installer consent, and `spm` interactive menus, responsibilities are cleanly split across 4 layers:

```mermaid
flowchart TB
  subgraph CLI_UI["src/app/* & npm lifecycle adapters (Interactive UX + Host Boundary)"]
    ER_MENU["app.pkg.error_report_cli\n(menu / get / set / preview)"]
    SPM_INIT["app.spm.cmd_init\n(binary_type, arg_mode, tui_core, error_report)"]
    SPM_DEPLOY["app.spm.cmd_deploy\n(npm-style repo deploy menu)"]
    SPK_INIT["app.spk_stub\n(silent default=not seed)"]
    NPM_HOOK["tools/npm-shared/error_report_postinstall.js\n(TTY/CI-guarded org vs tool consent)"]
  end

  subgraph HOST_IO["src/lib/nogc_sync_mut/incident & compute/* (Locked SDN Store & Transports)"]
    STORE["error_report_store_v1\n(~/.config/simple/error_report.sdn\n+ .simple/error_report.sdn)"]
    COMP_STORE["compute_policy_store_v1\n(~/.config/simple/config.sdn [compute:]\n+ compute_policy.sdn + first-select prompt)"]
    DISPATCH["error_report_dispatcher_v1\n(gh CLI / HTTPS URL / ask TTY prompt)"]
    OUTBOX["outbox_store_v1\n(Offline retry queue)"]
  end

  subgraph PURE["src/lib/common/incident & compute/* (Zero-I/O Pure Policy & Adapters)"]
    POLICY["error_report_policy_v1\n(Org -> Tool -> Project -> Env precedence)"]
    COMP_POLICY["compute_policy_v1\n(simd=true, gpu_offload=false,\nOrg/App/Default precedence)"]
    GH_ADAPTER["github_adapter_v1\n(github_plan_publication_v1 + secret_mask_v1)"]
  end

  ER_MENU --> STORE
  ER_MENU --> COMP_STORE
  SPK_INIT --> STORE
  SPK_INIT --> COMP_STORE
  SPM_INIT --> POLICY
  SPM_INIT --> COMP_POLICY
  DISPATCH --> POLICY
  DISPATCH --> GH_ADAPTER
  DISPATCH --> OUTBOX
  STORE --> POLICY
  COMP_STORE --> COMP_POLICY
  NPM_HOOK -. "SDN user file" .- STORE
  SPM_DEPLOY --> SPM_INIT
```

## 2. Boundary Table

| Layer | Owns | Excludes | Existing Dependencies Reused |
|---|---|---|---|
| Pure Incident Policy (`std.common.incident.error_report_policy_v1`) | Enums (`not/ask/always/inherit`, `gh/http/spool`, `severe/error/warn/info`), SDN codec, `config/tools/error_report_tools.sdn` 23-tool catalog defaults, org/tool precedence merge, URL/repo validation | Filesystem I/O, `env_get`, `process_run`, TTY prompts | `std.common.redaction.secret_mask_v1`, `std.common.incident.github_adapter_v1`, `std.common.sdn.*` |
| Pure Compute Policy (`std.common.compute.compute_policy_v1`) | `ComputeToggleV1` (`Allow`/`Disallow`/`Inherit`), default `simd: true`, `gpu_offload: false`, `config/tools/compute_policy_tools.sdn` catalog defaults, org/app/default precedence + `locked` org clamp + `SpkSimdTier` scalar mapping | Filesystem I/O, `env_get`, GPU driver calls | `std.common.spk.format.{SpkSimdTier}`, `std.common.sdn.*` |
| Pure Prerelease Policy (`app.spm.prerelease_policy`) | `SpmReleaseChannelKindV1` (`Stable`/`BetaRc`), `SpmPrereleaseModeV1` (`Disallow` default / `Allow` / `Inherit`), `spm_prerelease_policy.sdn` codec, SemVer/tag channel classification, CLI/env/org/pkg precedence, untrusted manifest downgrade guard | Filesystem I/O, network, `env_get` | `std.common.string_core` |
| Hosted Prerelease Store & CLI (`app.spm.prerelease_policy_store`) | Atomic read/write of user/project `spm_prerelease_policy.sdn`, `SIMPLE_SPM_CONFIG_DIR` / `SIMPLE_SPM_ALLOW_PRERELEASE` resolution, `spm config prerelease status/set/reset/menu`, enforcement across `pkg search`, `pkg tools`, `registry_install_cli`, and `spm` | Direct runtime externs (`rt_*`), registry HTTP | `std.nogc_sync_mut.io.{env_ops, file_ops, dir_ops}`, `std.common.json.value` |
| Hosted Policy Store & Dispatcher (`std.nogc_sync_mut.{incident,compute}.*`) | Locked atomic read/write of user/tool `error_report.sdn`, `config.sdn` `compute:` section, and `compute_policy.sdn`; `DO_NOT_TRACK=1` & `SIMPLE_SIMD`/`SIMPLE_GPU_OFFLOAD` env checks; `run_with_tool_error_report_guard_v1`; `gh` search/create/comment; interactive `ask` & first-select GPU prompts | Interactive menus, package scaffolding, registry PR assembly | `std.nogc_sync_mut.io.{file_ops,env_ops,process_ops}`, `outbox_store_v1`, `spool_sink_v1` |
| Install Consent Adapters (`app.spk_stub`, `tools/npm-shared/`) | Silent default-`not` initialization in `simple` self-install; TTY-only org-vs-tool prompt in `npm install` (skip if org configured or CI/non-TTY) | Unsolicited network calls, overwriting existing user config | Shared SDN schema matching `error_report_policy_v1` |
| SPM Workspace & Deploy Menus (`app.spm`, `app.pkg`) | Guided `spm create` / `spm init` (binary type, arg mode, `tui-core`, `error_report`), `simple error-report menu`, npm-like `spm deploy` workflow | Custom hosted registry server, unmasked dumps | `app.pkg.{pack_cli,publish_cli,register_cli,github_registration,tools_gh}`, `std.cli.*` |

## 3. Precedence & Install Consent Decision Flow

```mermaid
sequenceDiagram
  participant User as Developer / CI
  participant Inst as npm postinstall / spk_stub
  participant Store as ~/.config/simple/error_report.sdn
  participant Policy as Effective Policy Resolver
  participant GH as gh CLI / Webhook URL

  User->>Inst: Install package or Simple toolchain
  Inst->>Store: Read existing org policy for "ormastes"
  alt Org already configured OR CI=true OR !TTY
    Inst->>Store: Ensure default not only if file absent (spk_stub)
    Note over Inst,Store: Skip prompt cleanly (0 blocking)
  else Interactive TTY & Org not configured (npm postinstall)
    Inst->>User: Ask: [1] Not (default) [2] Tool only [3] Org (ormastes)
    User-->>Inst: Choice -> persist under org_policies or tool_policies
  end
  Note over Policy,GH: At runtime on severe/error event:
  Policy->>Policy: Env DO_NOT_TRACK=1 -> Project -> Tool -> Org -> Default(not)
  alt Resolved way == Not OR severity < level
    Note over Policy: Return BlockedPolicy (0 network calls)
  else Resolved way == Ask (TTY) or Always
    Policy->>GH: github_plan_publication_v1 (masked) -> idempotency search -> issue create/comment
  end
```

## 4. `direct-env-runtime-guard` Compliance
All new Simple modules strictly use `std.nogc_sync_mut.io.{env_ops, file_ops, process_ops, dir_ops}` and `std.cli.*` facades with **zero** raw `extern fn rt_env_*` or `rt_process_run*` declarations.
