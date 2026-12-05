<!-- codex-design -->
# Agent Tasks: Caret Multi-Subscription Login Agent (Parallel Carbon Lanes)

**Status:** Wave 0 In Progress / Contracts Freezing (2026-11-29).
**Local Research:** [caret_multi_subscription_login_agent.md](../../01_research/local/caret_multi_subscription_login_agent.md).
**Architecture:** [caret_multi_subscription_login_agent.md](../../04_architecture/caret_multi_subscription_login_agent.md).

## 1. Coordination Rules

- **Isolated worktrees:** Every lane works in an isolated `/tmp/<lane>-*` worktree on `work/<topic>` branched from fresh `origin/release/1.0.0`, targeting PR `--base release/1.0.0`. Never modify `/home/yoon/dev/simple` working tree.
- **Merge owner:** Root coordinator owns wave gating, PR merge ordering, and cross-lane integration checks.
- **Final independent reviewer:** Distinct reviewer verifies diffs, `sh scripts/audit/direct-env-runtime-guard.shs --working/--staged`, `find doc/06_spec -name '*_spec.spl' | wc -l == 0`, zero plaintext tokens/secrets, and zero OAuth/CAPTCHA/HW-key gate bypasses.
- **Ownership tags:** `caret-sub:<lane>:<step>`. Strictly zero overlapping file writes across Wave 1 parallel lanes.
- **Lower-model sidecar policy:** **N/A** for Wave 0 contracts and Wave 1 SSH/PTY/browser security boundaries; optional for Wave 2 UI mockups/SSpec scaffolding only under root-model final review.
- **Stop guard:** Verify each acceptance criterion at most once per session (max 6 verify/fix cycles total, max 3 per lane).

## 2. Frozen Shared Interfaces & Helpers (Wave 0 Freeze)

Wave 0 (`SUB-W0`) freezes these exact nominal types, enum variants, and pure functions in `src/lib/common/contracts/provider_cli/` before Wave 1 fan-out begins:

1. **`adapter_types_v1.spl`:**
   - `ProviderCliProviderV1`: `Codex`, `Claude`, `Gemini`, `Kimi`, `Agy`
   - `ProviderCliActionV1`: `Start`, `Resume`, `AuthInspect`, `Interrupt`, `Login`, `Logout`
2. **`adapter_v1.spl`:**
   - `decode_provider_cli_provider_v1`, `provider_cli_expected_version_v1` (incl. `Agy` -> `"1.5.19"`), `decode_provider_cli_version_v1`, `decode_provider_cli_help_v1`, `plan_provider_cli_action_v1`, `provider_cli_login_plan_v1`, `provider_cli_logout_plan_v1`
3. **`subscription_profile_v1.spl` & `__init__.spl`:**
   - Enums:
     - `SubscriptionAuthModeV1`: `BrowserOAuth`, `DeviceCode`, `ApiKeyEnv`, `AdcEnterprise`
     - `LoginBrowserBackendV1`: `SystemDefault`, `IsolatedCommonBrowser`, `RemoteUserRelay`, `SimpleWebBrowser`
     - `LoginHandoffStateV1`: `Idle`, `LaunchingCli`, `CapturingChallenge`, `AwaitingUserBrowser`, `AwaitingUserInput`, `VerifyingStatus`, `Authenticated`, `Failed`, `Cancelled`
   - Structs: `SubscriptionProfileV1`, `LoginChallengeV1`, `LoginEnvVarV1`, `LoginEnvPlanV1`, `SubscriptionRegistrySnapshotV1`
   - Pure functions:
     - `subscription_provider_name_v1`
     - `subscription_profile_new`
     - `subscription_env_plan_v1`
     - `login_env_plan_get_v1`
     - `subscription_registry_encode_sdn_v1`
     - `subscription_registry_decode_sdn_v1`
     - `login_challenge_parse_output_v1`
4. **Frozen SSpec `step("...")` & Helper Names (for Wave 2 SSpec):**
   - Steps: `"create isolated subscription profiles for claude, codex, kimi, and agy"`, `"plan local and remote login environments without secrets"`, `"capture oauth url, callback port, device code, and hw-key hint"`, `"open isolated browser or dedicated login tunnel without shell split"`, `"switch active subscription in cs dashboard and smux multi-launch"`
   - Unimplemented SSpec checkers must fail explicitly (`fail("subscription login oracle not implemented")`).

## 3. Parallel Carbon Lanes & Strict File Ownership

### Wave 0 — Research, Architecture, Plan & Frozen Common Contracts

| Lane ID | Role | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Verification Gate |
|---|---|---|---|---|
| `SUB-W0` | Research/Arch/Plan + Frozen Common Contracts | `doc/01_research/local/caret_multi_subscription_login_agent.md`, `doc/04_architecture/caret_multi_subscription_login_agent.md`, `doc/03_plan/agent_tasks/caret_multi_subscription_login_agent_carbon.md`, `src/lib/common/contracts/provider_cli/__init__.spl`, `src/lib/common/contracts/provider_cli/adapter_types_v1.spl`, `src/lib/common/contracts/provider_cli/adapter_v1.spl`, `src/lib/common/contracts/provider_cli/subscription_profile_v1.spl`, `test/01_unit/lib/common/contracts/provider_cli/subscription_profile_v1_spec.spl` | `N/A` | `subscription_profile_v1_spec.spl` + all existing `provider_cli` specs pass; `direct-env-runtime-guard.shs` pass; `doc/06_spec` `.spl` count == 0 |

### Wave 1 — Parallel Adapter & Caret Login Engine Lanes (Start After `SUB-W0` Merges)

| Lane ID | Role | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Verification Gate |
|---|---|---|---|---|
| `SUB-L1` | Desktop `shell_open.spl` Fix + Isolated Browser Launcher + Dedicated SSH Login Tunnel + `pane_backend.spl` Env Injection | `src/lib/nogc_sync_mut/desktop/shell_open.spl`, `src/lib/nogc_sync_mut/desktop/browser_launcher.spl`, `src/app/orchestrator/login_ssh_tunnel.spl`, `src/app/llm_caret/pane_backend.spl`, `test/01_unit/lib/nogc_sync_mut/desktop/shell_open_spec.spl`, `test/01_unit/app/orchestrator/login_ssh_tunnel_spec.spl` | `N/A` | Direct-argv `open_url` preserves `&` query params; `pane_spawn_env_at` emits validated env vars; loopback-only SSH login tunnel tears down cleanly without altering `ClearAllForwardings=yes` gateway transport |
| `SUB-L2` | Caret Subscription Store + Login Handoff State Machine Agent | `src/app/llm_caret/subscription_store.spl`, `src/app/llm_caret/subscription_login_agent.spl`, `src/app/llm_caret/agent_runtime.spl` (env passthrough wiring), `test/01_unit/app/llm_caret/subscription_store_spec.spl`, `test/01_unit/app/llm_caret/subscription_login_agent_spec.spl` | `N/A` | Store persists secret-free SDN (`0600`), state machine drives all 4 CLIs through `LoginChallengeV1` -> status check without reading/storing token values |
| `SUB-L3` | A2UI Subscription Surface, Authority Policy & Commands | `src/app/llm_caret/a2ui/cs_subscription_surface.spl`, `src/app/llm_caret/a2ui/cs_app_interface.spl`, `src/app/llm_caret/a2ui/cs_commands.spl`, `src/app/llm_caret/a2ui/cs_queries.spl`, `test/01_unit/app/llm_caret/a2ui_subscription_surface_spec.spl` | `N/A` | A2UI surface renders non-secret profile roster, URL/device-code/HW-key prompts, `sendDataModel: false`, default-deny authority |

### Wave 2 — Integration, `cs` / `smux` Switch & System Verification (Start After Wave 1 Merges)

| Lane ID | Role | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Verification Gate |
|---|---|---|---|---|
| `SUB-L4` | `cs` Dashboard / `smux` Multi-Subscription Switch + System SPipe Spec & Manual | `src/app/llm_caret/cs_main.spl`, `src/app/llm_caret/cs_dashboard.spl`, `src/app/llm_caret/caret_smux_multi_launch.spl`, `test/03_system/app/llm_caret/feature/caret_multi_subscription_login_spec.spl`, `doc/06_spec/03_system/app/llm_caret/feature/caret_multi_subscription_login_spec.md` | `N/A` | Multi-subscription `/subs` commands + concurrent `smux` panes with distinct isolated env vars; SPipe spec + manual pass with zero stubs/secret leaks |

## 4. Merge Order & Verification Policy

1. **Wave 0 (`SUB-W0`):** Freeze contracts and docs (`--base release/1.0.0`).
2. **Wave 1 (`SUB-L1`, `SUB-L2`, `SUB-L3`):** Execute in parallel on disjoint file sets against frozen `SUB-W0` contracts; merge in order `SUB-L1` -> `SUB-L2` -> `SUB-L3` (or independently once CI green).
3. **Wave 2 (`SUB-L4`):** Wire `cs` + `caret_smux_multi_launch.spl` + end-to-end SPipe suite after Wave 1 lands.
4. **Mandatory Gates per PR:**
   - All unit/integration/system specs for touched modules pass under `bin/simple test`.
   - `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` pass.
   - `find doc/06_spec -name '*_spec.spl' | wc -l` outputs `0`.
   - Security audit confirms zero plaintext secrets/tokens stored and zero OAuth/CAPTCHA/HW-key gate bypasses.
