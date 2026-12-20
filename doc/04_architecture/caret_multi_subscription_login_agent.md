# Architecture: Caret Multi-Subscription Login Agent (MDSOC 4-Layer)

**Status:** Wave 0 Frozen Design (2026-11-29)
**Local Research:** [caret_multi_subscription_login_agent.md](../../01_research/local/caret_multi_subscription_login_agent.md)
**Carbon Plan:** [caret_multi_subscription_login_agent_carbon.md](../../03_plan/agent_tasks/caret_multi_subscription_login_agent_carbon.md)

---

## 1. Architectural Principles & Security Invariants

1. **MDSOC 4-Layer Separation:** Pure contracts (`std.common.contracts.provider_cli`) contain zero I/O, zero `rt_*` calls, and zero secret state; adapters isolate OS/browser/PTY/SSH mechanics; Caret login agent & A2UI own workflow state; `cs` & `smux` bind profiles to live panes.
2. **Zero Secret Persistence:** Caret SDN registries store only non-secret profile metadata (`sub_id`, `provider`, `label`, `config_dir`, `auth_mode`, `region`, `email_hint`, `browser_backend`, `browser_profile_dir`, `adc_credentials_path`, `api_key_env_name`). Any SDN payload containing `token`, `access_token`, `refresh_token`, `secret`, `password`, `api_key`, or credential fields fails closed (`subscription-registry-secret-key-forbidden`).
3. **Human-in-the-Loop Gate Integrity:** Caret NEVER bypasses OAuth consent, CAPTCHA challenges, or FIDO2/WebAuthn hardware security key prompts (`hw_key_hint`). Caret captures the challenge (`auth_url`, `callback_port`, `device_code`, `is_google_oauth`, `hw_key_hint`), relays it cleanly to an interactive user browser (or displays the device code), and verifies completion via CLI status probes.
4. **Isolated CLI Homes:** Every subscription owns an isolated `config_dir` injected per process/pane (`CLAUDE_CONFIG_DIR`, `CODEX_HOME`, `KIMI_CODE_HOME`/`KIMI_HOME`/`HOME`, `HOME`/`XDG_CONFIG_HOME`), enabling concurrent multi-account execution without credential clobbering.

---

## 2. Four-Layer MDSOC Decomposition

```
+-----------------------------------------------------------------------+
| Layer 4: Caret Suite (`cs`) & `smux`/Remote Multi-Subscription Switch |
|   cs_main.spl, cs_dashboard.spl, caret_smux_multi_launch.spl          |
+-----------------------------------+-----------------------------------+
                                    | uses LoginEnvPlanV1 + SubscriptionStore
                                    v
+-----------------------------------------------------------------------+
| Layer 3: Caret Login Agent, SDN Store & A2UI Surface                  |
|   subscription_store.spl, subscription_login_agent.spl,               |
|   a2ui/cs_subscription_surface.spl, a2ui/cs_commands.spl              |
+-----------------------------------+-----------------------------------+
                                    | drives adapters via pure plans
                                    v
+-----------------------------------------------------------------------+
| Layer 2: Desktop, Browser, PTY & SSH Tunnel Adapters                  |
|   shell_open.spl (argv open_url), browser_launcher.spl,               |
|   pane_backend.spl (per-pane env), login_ssh_tunnel.spl               |
+-----------------------------------+-----------------------------------+
                                    | implements frozen Wave 0 contracts
                                    v
+-----------------------------------------------------------------------+
| Layer 1: Common Contracts (`src/lib/common/contracts/provider_cli/`)   |
|   adapter_types_v1.spl, adapter_v1.spl, subscription_profile_v1.spl   |
+-----------------------------------------------------------------------+
```

### Layer 1 — Common Contracts (`src/lib/common/contracts/provider_cli/`)
- **`adapter_types_v1.spl`:** Extends `ProviderCliProviderV1` with `Agy` and `ProviderCliActionV1` with `Login` and `Logout`, preserving all existing variants (`Codex`, `Claude`, `Gemini`, `Kimi`, `Start`, `Resume`, `AuthInspect`, `Interrupt`).
- **`adapter_v1.spl`:** Adds `Agy` (`1.5.19`) version/help/start/resume/auth-inspect planning plus `provider_cli_login_plan_v1` and `provider_cli_logout_plan_v1` allowlisted argv planners.
- **`subscription_profile_v1.spl` & `__init__.spl`:**
  - Enums: `SubscriptionAuthModeV1`, `LoginBrowserBackendV1`, `LoginHandoffStateV1`.
  - DTOs: `SubscriptionProfileV1`, `LoginChallengeV1`, `LoginEnvVarV1`, `LoginEnvPlanV1`, `SubscriptionRegistrySnapshotV1`.
  - Pure functions: `subscription_profile_new`, `subscription_env_plan_v1`, `login_env_plan_get_v1`, `subscription_registry_encode_sdn_v1`, `subscription_registry_decode_sdn_v1`, `login_challenge_parse_output_v1`.

### Layer 2 — Desktop, Browser, PTY & SSH Tunnel Adapters
- **`shell_open.spl` fix:** Replace `/bin/sh -c "xdg-open " + url` with direct argv `process_run("xdg-open", [url])` (Linux) / `process_run("open", [url])` (macOS) and scheme allowlist (`http://`, `https://`) so OAuth `&` query parameters never split in a shell.
- **Browser Launcher & `BROWSER` Hook:**
  - `SystemDefault`: invokes fixed `open_url`.
  - `IsolatedCommonBrowser`: launches `google-chrome` / `chromium` / `firefox` with `--user-data-dir=<browser_profile_dir>` (or `-profile`) so multiple Google/Claude accounts stay isolated in separate browser cookie jars while retaining full WebAuthn/FIDO2 hardware-key support.
  - `RemoteUserRelay`: injects a `BROWSER` hook script on the remote host that prints the OAuth URL cleanly to stdout/IPC without launching a headless remote browser, forwarding the URL + tunnel port to the local operator's browser.
  - `SimpleWebBrowser`: future backend variant reserved for when `browser_engine` reaches full OAuth + WebAuthn parity.
- **Per-Pane Env Injection (`pane_backend.spl`):** Extend POSIX launcher script generation (`posix_pane_launcher_create`) and `pane_spawn_at` with an env-var list (`[(name, value)]`), validated against ASCII control/null bounds, so `smux`/`tmux` panes carry exact `LoginEnvPlanV1.env_vars`.
- **Dedicated Login SSH Tunnel (`login_ssh_tunnel.spl`):** Because `server_ssh_transport_v1.spl` enforces `ClearAllForwardings=yes`, remote `BrowserOAuth` flows (`claude`, `codex`, `agy` with `127.0.0.1:<port>` callback) open a dedicated, loopback-bound, time-bounded `ssh -N -L 127.0.0.1:<local_port>:127.0.0.1:<remote_port>` tunnel using the verified `ServerSshProfileV1` identity/known_hosts and tear it down immediately when login settles or cancels.

### Layer 3 — Caret Login Agent, Store & A2UI Surface
- **Subscription Store:** Loads/saves `SubscriptionRegistrySnapshotV1` in SDN via `subscription_registry_encode_sdn_v1` / `subscription_registry_decode_sdn_v1` with atomic write and `0600` permissions; never stores tokens.
- **Login Handoff Agent State Machine:**
  `Idle -> LaunchingCli -> CapturingChallenge -> (AwaitingUserBrowser | AwaitingUserInput) -> VerifyingStatus -> Authenticated | Failed | Cancelled`
  1. Computes `LoginEnvPlanV1` via `subscription_env_plan_v1(profile, is_remote, hook_path)`.
  2. Spawns CLI login process (or interactive `agy` OAuth) inside an isolated PTY/pane with `env_vars`.
  3. Streams output chunks through `login_challenge_parse_output_v1` to detect `auth_url`, `callback_port`, `device_code`, `is_google_oauth`, and `hw_key_hint`.
  4. If `requires_tunnel && callback_port > 0`, opens the dedicated loopback login tunnel and rewrites the display URL port if local port differs.
  5. Dispatches URL via selected `LoginBrowserBackendV1` (or displays device code + Google/HW-key prompt in A2UI).
  6. Runs read-only verification (`claude auth status --json`, `codex login status`, `kimi doctor`, or isolated credential file presence check for `agy`) before marking `Authenticated`.
- **A2UI Surface (`cs_subscription_surface.spl`):** Displays non-secret subscription roster, default/active badges, current `LoginHandoffStateV1`, copyable auth URL / device code, explicit WebAuthn/FIDO2 prompt banner when `hw_key_hint == true`, and `Verify` / `Cancel` / `Logout` actions under `sendDataModel: false` and default-deny authority rules.

### Layer 4 — Caret Suite (`cs`) & `smux`/Remote Multi-Subscription Switch
- **`cs` Dashboard & Commands:** Adds `/subs list`, `/subs add`, `/subs login <sub_id>`, `/subs switch <sub_id>`, `/subs logout <sub_id>` without breaking existing `/launch` or `/a2ui` flows.
- **Multi-Pane & Remote Launch (`caret_smux_multi_launch.spl`):** Resolves each agent's assigned `sub_id` (or provider default) to its `LoginEnvPlanV1` and injects its isolated environment into the pane launcher so multiple subscriptions run concurrently in side-by-side `smux` panes or remote SSH sessions.
