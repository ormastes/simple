# Detail Design: Remote Error Reporting (`SDN`/`gh`/URL), App Workspaces & SPM Deploy Menu

Date: 2026-12-08
Architecture: [remote_error_report_and_spm_deploy.md](../04_architecture/remote_error_report_and_spm_deploy.md)

---

## 1. Data Models & Enumerations

### 1.1 `src/lib/common/incident/error_report_policy_v1.spl`
```simple
pub enum ErrorReportWayV1:
    Not
    Ask
    Always
    Inherit

pub enum ErrorReportMethodV1:
    GitHub
    HttpUrl
    SpoolOnly

pub enum ErrorReportLevelV1:
    Severe    # Critical incidents only
    Error     # Critical + High
    Warn      # Critical + High + Medium
    Info      # All severity levels

pub struct OrgErrorReportPolicyV1:
    org: text
    default_way: ErrorReportWayV1
    method: ErrorReportMethodV1
    level: ErrorReportLevelV1
    gh_repo: text
    url: text
    configured: bool

pub struct ToolErrorReportPolicyV1:
    org: text
    tool: text
    way: ErrorReportWayV1          # Inherit falls back to org.default_way
    method: ErrorReportMethodV1?
    level: ErrorReportLevelV1?
    gh_repo: text
    url: text

pub struct ErrorReportConfigDocumentV1:
    schema_version: i64
    org_policies: [OrgErrorReportPolicyV1]
    tool_policies: [ToolErrorReportPolicyV1]

pub struct EffectiveErrorReportPolicyV1:
    org: text
    tool: text
    way: ErrorReportWayV1          # Never Inherit after resolution
    method: ErrorReportMethodV1
    level: ErrorReportLevelV1
    gh_repo: text
    url: text
    source: text                   # "env:DO_NOT_TRACK" | "project" | "tool" | "org" | "default"
```

### 1.2 Canonical SDN Storage Format (`~/.config/simple/error_report.sdn` & `.simple/error_report.sdn`)
```sdn
schema: "simple.error-report-config/v1"
default_org: "ormastes"
default_way: not

org_policies |org, default_way, method, level, gh_repo, url, configured|
    ormastes, not, gh, severe, "ormastes/simple", "", true

tool_policies |org, tool, way, method, level, gh_repo, url|
    ormastes, simple_mcp_server, ask, gh, error, "ormastes/simple", ""
    ormastes, caret, inherit, "", "", "", ""
```
When `default_way: not` is stored or an org row is absent, resolution MUST produce `way: ErrorReportWayV1.Not` cleanly without prompting or network activity.

### 1.2b Shipped All-Tools `gh` Catalog (`config/tools/error_report_tools.sdn`)
Every shipped Simple binary (all 23 tools: `simple`, `pkg`, `spm`, `simple_interpreter`, `simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`, `serial_mcp`, `sj`, `cmm_lsp`, `t32_mcp`, `t32_lsp_mcp`, `t32_cli`, `caret`, `cs`, `smux`, `ide`, `editor`, `svim`, `devhub`, `macos_sandbox_worker`, `macos_sandbox_host`) is declared in `config/tools/error_report_tools.sdn` with:
- `support: true`, `org: ormastes`, `method: gh`, `gh_repo: "ormastes/simple"`, `level: severe`, **`default_way: not`**.
- `stdio_protocol: true` on the 6 JSON-RPC servers (`simple_mcp_server`, `simple_lsp_mcp_server`, `serial_mcp`, `t32_mcp`, `t32_lsp_mcp`, `cmm_lsp`). When `way == Ask` and `stdio_protocol == true`, `run_with_tool_error_report_guard_v1` records to `.simple/outbox` instead of reading/writing interactive stdin/stdout so JSON-RPC framing is never corrupted.

### 1.3 Precedence Resolution Rules
`resolve_effective_error_report_policy_v1(org, tool, user_doc, project_doc, do_not_track, env_way_override)`:
1. If `do_not_track` (`DO_NOT_TRACK=1` or `SIMPLE_NO_TELEMETRY=1`): return `way = Not, source = "env:DO_NOT_TRACK"`.
2. Check `project_doc` (`tool_policies` matching `(org, tool)`, then `org_policies` matching `org`).
3. Check `user_doc` (`tool_policies` matching `(org, tool)`, then `org_policies` matching `org`).
4. For `way`: first non-`Inherit` match wins; if none found, fallback to `Not` (`source = "default"`).
5. For `method`, `level`, `gh_repo`, `url`: most specific non-empty override wins (`project tool -> user tool -> project org -> user org -> ("gh", "severe", "", "")`).
6. Check optional `SIMPLE_ERROR_REPORT_WAY` env override **only** to downgrade (`not` / `ask`), never to escalate `not -> always` silently against an explicit `not` policy unless explicitly tested/flagged (`SIMPLE_ERROR_REPORT_FORCE_ASK` forbidden in production paths).

### 1.4 Validation Rules (Fail-Closed)
- Reject unknown `way`, `method`, or `level` strings with descriptive `Err(...)`.
- Reject invalid GitHub `gh_repo` (must match `owner/name` via `_is_valid_repo_slug`, no `..` or whitespace).
- For `url`: when non-empty with `method == HttpUrl`, require `https://` prefix (allowing `http://127.0.0.1` or `http://localhost` only in explicit local test harnesses), max length 512 bytes, no control chars or whitespace.

---

## 2. Outbound `gh` & URL Dispatcher (`error_report_dispatcher_v1.spl`)

1. Resolve effective policy and check `policy.way`:
   - `Not`: return `DispatchSkipped(reason: "disabled_by_policy")` (`0` process/network calls).
   - `Ask`: check TTY & non-CI; format redacted preview using `github_plan_publication_v1` (with `mode = DryRun`) or HTTP payload summary; prompt `[s]end once / [a]lways for tool / [n]o (default N)`. Non-TTY returns `DispatchSkipped(reason: "non_interactive_ask_declined")`.
   - `Always`: proceed if severity meets `policy.level`.
2. Severity comparison: `Critical >= Severe (3)`, `High >= Error (2)`, `Medium >= Warn (1)`, `Low/Info >= Info (0)`.
3. Outbox lifecycle (`OutboxStoreV1`):
   - Enqueue redacted payload keyed by `gh:<repo>:<bug_id>` (or `http:<url>:<occurrence_id>`).
   - Transition `Pending -> InFlightUncertain` BEFORE spawning child transport.
   - For `method == GitHub`:
     1. Run `gh issue list --repo <repo> --state all --search "<!-- simple-idempotency-key:<key> --> in:body" --json number,url,state`.
     2. If existing issue found -> `gh issue comment <num> --repo <repo> --body <masked_note>`, transition outbox `Acked`.
     3. Else -> `gh issue create --repo <repo> --title <masked_title> --body <masked_body> [--label ...]`, parse issue URL/number, transition outbox `Acked`.
     4. On command failure -> `outbox_mark_retryable_failure_v1` (or keep `InFlightUncertain` if subprocess exit/network outcome was ambiguous after create attempt).
   - For `method == HttpUrl`:
     1. Run `curl -fsS --max-time 10 -H "Content-Type: application/json" -d @<temp_masked_payload> <url>` with sanitized JSON body.

---

## 3. Installer Consent Details (`npm` & `simple` self-install)

- **NPM (`tools/npm-shared/error_report_postinstall.js`, called by `package.json` `postinstall`):**
  - Reads org metadata (`org: "ormastes"` or scoped `@simple-lang` -> `"ormastes"`), tool name (e.g. `simple_mcp_server`).
  - Resolves user config file (`XDG_CONFIG_HOME` / `APPDATA` / `HOME`).
  - Parses existing `org_policies` row for `org`: if `configured == true`, prints one quiet line (or silent) and **skips asking**.
  - If `CI` / `!process.stdin.isTTY` / `!process.stdout.isTTY`: keeps default `not`, exits `0`.
  - Otherwise asks:
    1. Apply setting to `(N)ot allowed [default]`, `(T)his tool only (<tool>)`, or `(O)rg-wide (<org>)`?
    2. If T or O: pick `way` (`ask` [default] | `always`), `method` (`gh` [default] | `http` | `spool`), `level` (`severe` [default] | `error` | `warn` | `info`), plus optional `gh_repo` / `url`.
  - Atomically writes updated `~/.config/simple/error_report.sdn`.
- **Simple Self-Installer (`src/app/spk_stub/main.spl`):**
  - During `spk-installer/1` install completion, calls `bootstrap_simple_self_install_config_v1(user_config_path, "ormastes")`.
  - If `error_report.sdn` already exists and has any configured `ormastes` row: **no-op, never prompts, never overwrites**.
  - If absent: writes `default_way: not` for `ormastes` (`configured: true`) so future `simple` / tool runs default cleanly to `not` without asking.

---

## 4. App Workspace Extensions (`src/app/spm/manifest.spl` & `cmd_init.spl`)

Extend `SpmManifest` and `package.sdn`:
```sdn
app_profile:
    profile: "tui-core"
    binary_type: "tui"       # cli | tui | gui | service | lib | plugin
    arg_mode: "subcommands"  # no-arg | args | subcommands
    ui_tier: "core"          # none | core | heavy
    tui_core: true
    gc_mode: "nogc"

error_report:
    support: false           # true | false (false = zero incident/report deps)
    org: "ormastes"
    tool: ""
    default_way: not
    method: gh
    level: severe
    gh_repo: ""
    url: ""

compute:
    org: "ormastes"
    simd: true               # true | false (default: true; false forces SpkSimdTier.Scalar)
    gpu_offload: false       # false | true (default: false; untrusted manifest cannot self-enable)
    gpu_capable: false       # true | false (triggers first-select GPU prompt when unconfigured)
    gpu_backend: "probe"     # probe | cuda | vulkan | metal | none
```
When `error_report.support == false`, `_scaffold_main_source` emits a minimal entrypoint with zero `std.nogc_sync_mut.incident` imports. When `error_report.support == true`, it wires `error_report_policy_v1` / `SpoolIncidentSinkV1` initialization cleanly behind user consent (`not` by default). Similarly, when `compute.gpu_capable == false` or resolved `gpu_offload == false`, zero GPU backend probe calls are emitted.

---

## 5. Interactive Menus (`error-report menu` & `spm deploy`)

Both `simple error-report menu` (`spm config error-report`) and `spm deploy` share a compact `tui-core` line/box renderer with numbered/keystroke navigation on TTY and deterministic `--dry-run` / `--yes` / scripted `--menu-script=...` paths for non-interactive automation and executable testing:
- `spm deploy`:
  - Subcommands: `spm deploy` (interactive menu on TTY; guided steps) | `spm deploy --dry-run` | `spm deploy --yes --registry-binding=...`
  - Uses existing `app.pkg.pack_cli`, `app.pkg.publish_cli` (`preflight_local_package_publication`, `package_submission_proposal`), `app.pkg.register_cli`, and `gh release upload`.

---

## 6. Default, Org, App & `spm` Compute Policy (`simd` & `gpu_offload`)

### 6.1 `src/lib/common/compute/compute_policy_v1.spl`
```simple
pub enum ComputeToggleV1:
    Allow       # true
    Disallow    # false
    Inherit     # defer to parent scope (org / default config)

pub struct DefaultComputeConfigV1:
    simd: bool                 # default: true
    gpu_offload: bool          # default: false
    gpu_backend: text          # default: "probe"

pub struct OrgComputePolicyV1:
    org: text
    simd: ComputeToggleV1      # default: Allow (true)
    gpu_offload: ComputeToggleV1 # default: Disallow (false)
    locked: bool               # true => per-app cannot escalate past Disallow
    gpu_configured: bool       # true => skip first-select GPU prompt for org apps

pub struct AppComputePolicyV1:
    org: text
    app: text
    simd: ComputeToggleV1      # Inherit falls back to org/default (true)
    gpu_offload: ComputeToggleV1 # Inherit falls back to org/default (false)
    gpu_backend: text
    gpu_configured: bool       # true => skip first-select GPU prompt for this app

pub struct ComputePolicyDocumentV1:
    schema_version: i64
    defaults: DefaultComputeConfigV1
    org_policies: [OrgComputePolicyV1]
    app_policies: [AppComputePolicyV1]

pub struct EffectiveComputePolicyV1:
    org: text
    app: text
    simd: bool
    gpu_offload: bool
    gpu_backend: text
    simd_tier_policy: text     # "baseline_or_host" | "scalar"
    prompt_needed: bool        # true only when interactive & gpu_capable & !gpu_configured
    source: text               # "cli_or_env" | "project" | "user_app" | "user_org" | "org_locked" | "default_config" | "built_in"
```

### 6.2 Canonical SDN Files (`~/.config/simple/config.sdn` & `compute_policy.sdn`)
In `~/.config/simple/config.sdn` (alongside existing `environment_variants:` read by `environment_variant_policy_sources_v1.spl`):
```sdn
compute:
    simd: true
    gpu_offload: false
    gpu_backend: "probe"
```
In `~/.config/simple/compute_policy.sdn` (and optional `.simple/compute_policy.sdn`):
```sdn
schema: "simple.compute-policy-config/v1"
default_org: "ormastes"
default_simd: true
default_gpu_offload: false

org_policies |org, simd, gpu_offload, locked, gpu_configured|
    ormastes, allow, disallow, false, true

app_policies |org, app, simd, gpu_offload, gpu_backend, gpu_configured|
    ormastes, ide, inherit, allow, "vulkan", true
    ormastes, tiny-ping, disallow, disallow, "none", true
```

### 6.3 Precedence, Untrusted Manifest Rule & First-Select Prompt
`resolve_effective_compute_policy_v1(org, app, manifest_simd, manifest_gpu_capable, user_cfg, project_doc, user_doc, cli_simd, cli_gpu, env_simd, env_gpu)`:
1. **CLI / Env Override:** `--simd` / `--no-simd` (`SIMPLE_SIMD=1|0`) and `--gpu` / `--no-gpu` / `--gpu-offload=...` (`SIMPLE_GPU_OFFLOAD=1|0`) win immediately.
2. **Locked Org Disallow Clamp:** If user/project `org_policies` has `locked == true` and `simd == Disallow` or `gpu_offload == Disallow`, cap child `app_policies` to `false` (`source = "org_locked"`).
3. **App -> Org -> Default Config Resolution:** Check `project_doc.app_policies`, `user_doc.app_policies`, `project_doc.org_policies`, `user_doc.org_policies`, `~/.config/simple/config.sdn` `compute:` (`DefaultComputeConfigV1`), and finally built-in defaults (`simd = true`, `gpu_offload = false`).
4. **Untrusted `package.sdn` Rule:** An app manifest (`manifest_simd: false`) CAN lower `simd` to `false` (`SpkSimdTier.Scalar`), and declare `gpu_capable: true`, but `package.sdn` alone MUST NEVER raise `gpu_offload` to `true` without an `allow` record in `compute_policy.sdn` or explicit CLI/env enable.
5. **First-Select Prompt (`prompt_gpu_offload_first_select_v1`):** When `manifest_gpu_capable == true` AND neither `app_policies` nor `org_policies` has `gpu_configured == true`, set `prompt_needed = true`. Interactive `spm install` / `spm create` / `npm install` asks once (`[1] Disabled (false) [default]`, `[2] Enable this app`, `[3] Enable entire org`, `[4] Disallow entire org`), persists `gpu_configured: true`, and never re-prompts. CI/non-TTY/`spk_stub` skips prompting (`0 ms`, `gpu_offload = false`).

### 6.4 Validation Rules (Fail-Closed)
- Reject unknown toggle tokens (anything other than `allow`/`true`, `disallow`/`false`, `inherit`) and unsupported `gpu_backend` names (valid set: `probe`, `cuda`, `vulkan`, `metal`, `opencl`, `none`).
- Never silently mutate `config.sdn` or `compute_policy.sdn` when SDN parsing fails.

---

## 7. SPM Beta/RC Prerelease Search & Download Policy (`src/app/spm/prerelease_policy.spl` + `prerelease_policy_store.spl`)

1. **Channel Classification (`classify_version_channel_v1`):**
   - Tags starting with `rc-` or SemVer strings containing `-<prerelease>` before `+` classify as `SpmReleaseChannelKindV1.BetaRc`; build metadata alone (`1.2.3+20261208`) remains `Stable`.
   - GitHub Releases entries also propagate `prerelease == true` into `tools_release_entry_channel_v1`.
2. **Canonical SDN Schema (`spm_prerelease_policy.sdn`):**
   - Uses `schema: "simple.spm-prerelease-policy/v1"`, top-level `default_search: disallow`, `default_download: disallow`, `org_policies |org, search, download, lock_state|`, and `package_policies |org, pkg, search, download|`.
3. **Precedence & Enforcement:**
   - CLI (`--beta` / `--rc` / `--prerelease` vs `--no-beta` / `--no-rc` / `--no-prerelease`) -> Env (`SIMPLE_SPM_ALLOW_PRERELEASE` / `SPM_ALLOW_PRERELEASE`) -> `org_locked` disallow clamp -> project `package_policies` -> user `package_policies` -> project `org_policies` -> user `org_policies` -> project/user defaults -> `config.sdn` (`spm:`/`prerelease:`) -> built-in `Disallow`.
   - Wired across `spm search`, `spm install`, `spm config prerelease`, `pkg search`, `pkg tools list|install`, `pkg install-tools`, and `pkg install @org/pkg@ver`.
