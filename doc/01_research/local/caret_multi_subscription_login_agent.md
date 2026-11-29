# Local Research: Caret Multi-Subscription Login Agent

**Date:** 2026-11-29
**Scope:** Verified host CLI authentication mechanisms, desktop/browser/PTY/SSH gaps, and multi-subscription isolation requirements for `claude`, `codex`, `kimi`, and `agy`.
**Security Invariant:** Zero plaintext tokens, OAuth secrets, cookies, or passwords may be persisted in Caret registries, SDN configs, logs, or docs; Caret NEVER bypasses OAuth, CAPTCHA, or FIDO2/WebAuthn hardware-key gates.

---

## 1. Verified Host CLI Authentication Mechanisms (Linux x86_64)

All CLI flags and behaviors below were directly verified against the installed binaries on this Linux host. Note that `src/lib/common/contracts/provider_cli/adapter_v1.spl` retains pinned probe versions (`Codex 0.169.0`, `Claude 2.1.325`, `Gemini 0.68.0`, `Kimi 2.5.3`) for backward compatibility with existing versioned adapters while adding `Agy 1.5.19`.

| CLI | Observed Binary & Version | Auth / Login Commands | Status / Inspect Command | Logout Command | Profile / Credential Isolation Env Vars | Auth Modes |
|---|---|---|---|---|---|---|
| `claude` | `/home/yoon/.local/bin/claude` (`2.1.332 (Claude Code)`) | `claude auth login [--claudeai \| --console] [--email <email>] [--sso]` | `claude auth status [--json \| --text]` | `claude auth logout` | `CLAUDE_CONFIG_DIR` (+ `BROWSER` hook) | `BrowserOAuth`, `AdcEnterprise` (`--sso`), `ApiKeyEnv` |
| `codex` | `/home/yoon/.local/bin/codex` (`codex-cli 0.172.0`) | `codex login [--device-auth \| --with-api-key \| --with-access-token]` | `codex login status` | `codex logout` | `CODEX_HOME` (+ `BROWSER` hook for browser OAuth) | `BrowserOAuth`, `DeviceCode` (`--device-auth`), `ApiKeyEnv` |
| `kimi` | `/home/yoon/.kimi-code/bin/kimi` (`2.8.0`) | `kimi login [--region mainland-cn \| global]` (`mainland-cn` -> `kimi.com`, `global` -> `kimi.ai`) | `kimi doctor [config \| tui]` (no dedicated read-only auth status command; credentials under `credentials/` and `oauth/`) | None (remove isolated profile dir) | `KIMI_CODE_HOME` (primary binary lookup), `KIMI_HOME`, `HOME` | `DeviceCode` (default device-code flow), `ApiKeyEnv` |
| `agy` | `/home/yoon/.local/bin/agy` (`1.5.19`) | No `login`/`auth` subcommand in `agy --help`; triggers interactive OAuth on startup (`Starting OAuth authentication flow`) or enterprise ADC | External file/env inspection only (e.g. `$HOME/.gemini/antigravity-cli/antigravity-oauth-token` & `settings.json` existence; never read/copy token contents into Caret state) | None (remove isolated profile dir) | `HOME`, `XDG_CONFIG_HOME`, `GOOGLE_APPLICATION_CREDENTIALS`, `GOOGLE_CLOUD_LOCATION` | `BrowserOAuth` (Google OAuth + localhost callback), `AdcEnterprise` |

### Key Observations per CLI

1. **Claude (`claude auth`):**
   - `claude auth login` defaults to `--claudeai` (Claude subscription), supports `--email <email>` pre-fill and `--sso` for enterprise SSO, and `--console` for API usage billing.
   - `claude auth status --json` provides machine-readable JSON authentication status without mutating credentials.
   - Setting `CLAUDE_CONFIG_DIR=<isolated_dir>` cleanly isolates multiple Claude subscriptions side by side.
2. **Codex (`codex login` / `codex logout`):**
   - `codex login` runs browser OAuth with a localhost callback (`127.0.0.1` / `localhost`, e.g. port `1455`) by default.
   - `codex login --device-auth` uses device-code flow (`XXXX-XXXX`), avoiding any localhost callback or SSH port tunnel on remote hosts.
   - `codex login status` reports current login state and `codex logout` removes stored credentials inside `CODEX_HOME`.
   - Setting `CODEX_HOME=<isolated_dir>` isolates Codex credentials and `config.toml` per subscription.
3. **Kimi (`kimi login` / `kimi doctor`):**
   - `kimi login --region mainland-cn|global` uses a device-code flow (`XXXX-XXXX`) against `kimi.com` (`mainland-cn`) or `kimi.ai` (`global`).
   - Binary inspection confirms `env["KIMI_CODE_HOME"] ?? join(osHomeDir, ".kimi-code")` as the primary home directory lookup (`KIMI_HOME` and `HOME` are set alongside `KIMI_CODE_HOME` for full compatibility across versions).
   - `kimi doctor` validates `config.toml` / `tui.toml`; there is no standalone `auth status` or `logout` subcommand.
4. **Agy (`agy`):**
   - `agy --help` exposes `--print`, `--output-format` (`text|json|stream-json`), `--model`, `--conversation` (alias `--resume`), `--settings`, and subcommands (`acp`, `agent`, `conversations`, `mcp`, `remote-control`, etc.), with no `login` or `logout` verb.
   - Interactive OAuth runs inside the CLI startup flow (`Starting OAuth authentication flow`), using Google OAuth (`accounts.google.com`) and persisting credentials under `$HOME/.gemini/antigravity-cli/antigravity-oauth-token` alongside `settings.json`.
   - Enterprise environments can also authenticate via Application Default Credentials (`GOOGLE_APPLICATION_CREDENTIALS`, `GOOGLE_CLOUD_LOCATION`). Isolating `HOME` and `XDG_CONFIG_HOME` isolates `agy` profiles without cross-contamination.

---

## 2. Observed Infrastructure Gaps in Current Tree

### 2.1 `shell_open.spl` `/bin/sh -c` `&` Bug
- **File:** `src/lib/nogc_sync_mut/desktop/shell_open.spl` (lines 13–24).
- **Issue:** `open_url(url)` invokes:
  - Linux: `process_run("/bin/sh", ["-c", "xdg-open " + url])`
  - macOS: `process_run("/bin/sh", ["-c", "open " + url])`
- **Impact:** OAuth 2.0 authorization URLs contain multiple `&`-separated query parameters (`?client_id=...&redirect_uri=...&state=...&code_challenge=...`). Passing an unquoted URL to `/bin/sh -c` causes the POSIX shell to split at the first `&`, backgrounding `xdg-open` with a truncated URL and executing the remaining query parameters as shell commands! Furthermore, `process_run` blocks if the browser/opener stays attached.
- **Fix (Wave 1 `SUB-L1`):** Replace `/bin/sh -c` concatenation with direct argv invocation (`process_run("xdg-open", [url])` / `open` / non-blocking launcher) and validate `http://`/`https://` URL schemes before dispatch.

### 2.2 `pane_backend.spl` Per-Pane Environment Gap
- **File:** `src/app/llm_caret/pane_backend.spl` (lines 161–168, 378–416, 614–647).
- **Issue:** `posix_pane_launcher_create` hardcodes `env -u TMUX -u TMUX_PANE TERM=xterm-256color <cmd> <args...>`, and neither `_smux_spawn` nor `pane_spawn_at` accepts an environment map `{text: text}`. On Windows, ConPTY `smux_pane_spawn_pty` inherits the parent process environment.
- **Impact:** `cs` dashboard and `caret_smux_multi_launch.spl` cannot launch two panes running the same CLI with distinct `CLAUDE_CONFIG_DIR`, `CODEX_HOME`, `KIMI_CODE_HOME`, `HOME`, `XDG_CONFIG_HOME`, or `BROWSER` hook settings.
- **Fix (Wave 1 `SUB-L1`):** Add env-aware spawn helpers (`pane_spawn_env_at` / launcher env emission with strict key/value validation, never logging secret values) and wire `LoginEnvPlanV1.env_vars` into pane creation.

### 2.3 `ClearAllForwardings=yes` SSH Gateway vs Dedicated Login Tunnel
- **Files:** `src/app/orchestrator/server_ssh_transport_v1.spl` (line 26), `src/app/build/scheduler/trusted_*.spl`.
- **Issue:** The Caret/Simple orchestrator SSH transport strictly enforces `-o ClearAllForwardings=yes -o ForwardAgent=no` on the authenticated gateway channel so RPC calls cannot accidentally expose arbitrary port forwards.
- **Impact:** Remote browser OAuth (`claude`, `codex`, `agy`) binds an ephemeral callback server on the remote host's `127.0.0.1:<port>` (or `localhost:<port>`). That callback cannot traverse the `ClearAllForwardings=yes` gateway connection.
- **Fix (Wave 1 `SUB-L1`):** When `LoginEnvPlanV1.requires_tunnel` is `true` and `LoginChallengeV1.callback_port > 0`, open a **separate, dedicated, loopback-only login tunnel** (`ssh -N -L 127.0.0.1:<local_port>:127.0.0.1:<remote_port>`) bound to the verified `ServerSshProfileV1` identity/known_hosts, hand the rewritten URL to `RemoteUserRelay`, and tear down the tunnel immediately upon `Authenticated`, `Failed`, `Cancelled`, or timeout. Prefer `DeviceCode` (`codex login --device-auth`, `kimi login`) whenever available remotely so no tunnel is required.

### 2.4 `SimpleWebBrowser` Future Backend vs Current Common Browsers
- **Files:** `src/lib/gc_async_mut/gpu/browser_engine/*`, `doc/03_plan/agent_tasks/simple_web_browser_production_hardening.md`.
- **Observation:** `SimpleWebBrowser` is an experimental/hardening HTML/CSS/DrawIR browser engine. Modern provider OAuth flows (especially Google OAuth for `agy` and enterprise SSO for `claude`) rely heavily on complex JS/cookies, anti-bot checks, CAPTCHAs, and FIDO2/WebAuthn hardware security keys (`hw_key_hint`), which `SimpleWebBrowser` does not yet support.
- **Decision:** Model `LoginBrowserBackendV1` with `SystemDefault`, `IsolatedCommonBrowser` (dedicated `--user-data-dir` / `-profile` on Chrome, Chromium, or Firefox), `RemoteUserRelay` (user's local workstation browser over tunnel/device code), and `SimpleWebBrowser` (reserved future backend). Never automate or bypass OAuth/CAPTCHA/WebAuthn prompts.
