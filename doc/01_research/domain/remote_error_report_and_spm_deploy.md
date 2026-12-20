# Domain Research: Opt-In CLI Crash Reporting, NPM Install Consent & Package Deploy Workflows

Date: 2026-12-08

## 1. Opt-In Error & Crash Reporting Patterns Across Ecosystems
- **Default-Off & Informed Consent (Go Telemetry, Deno, Wrangler):**
  - Go telemetry stays strictly disabled/local-only by default (`go telemetry off` / local counters unless explicitly opted in), ensuring zero unsolicited outbound requests on first run or CI.
  - Deno treats remote error-reporting URLs (`errorReporting.url`) as explicit developer-configured endpoints and never phones home implicitly.
  - Cloudflare Wrangler captures crashes locally first, prints the diagnostic path, prompts interactively only when attached to a TTY, and automatically defaults to `no` in non-interactive or CI environments.
- **Global Privacy Signal (`DO_NOT_TRACK=1`):**
  - Respecting `DO_NOT_TRACK=1` (and `NO_TELEMETRY` / `CI=true`) as a top-priority runtime override prevents accidental leakage even when a user or org config previously opted in.
- **Pre-Send Secret Redaction & Bounded Payloads:**
  - Every transmitted payload (GitHub issue draft or HTTP JSON/SDN report) must strip API tokens, local filesystem paths/PII, and unbounded logs before leaving the machine, and show the exact preview in interactive `ask` mode.

## 2. Organizational Hierarchy & Precedence
- Enterprise and multi-tool ecosystems (such as Git config `--system`/`--global`/`--local` and org-scoped npm `.npmrc` settings) group policies by **publisher/organization** (`org`), with **per-tool** (`tool`) and **environment** (`DO_NOT_TRACK`, `SIMPLE_ERROR_REPORT_WAY`) overrides:
  - Org-wide default eliminates repetitive onboarding prompts across tools from the same org (e.g., `@simple-lang/*` tools sharing org `ormastes` or `simple-lang`), while still letting a user keep org=`not` and opt in only a specific tool (`simple_mcp_server`).
  - Conversely, when an org policy is already configured (`not` or `always`), installing another tool in the same org must **skip re-asking** cleanly.

## 3. NPM `postinstall` & Self-Installer Onboarding Safety
- **Non-Interactive & npm 12+ Resilience:**
  - Modern npm versions restrict lifecycle scripts (`allowScripts`) and run in headless CI containers.
  - Any `postinstall` prompt MUST check `process.stdin.isTTY && process.stdout.isTTY && !process.env.CI` (plus org config existence check) and exit `0` cleanly with default `not` when non-TTY, CI, or pre-configured.
  - Because `postinstall` scripts may be skipped under locked-down npm settings, every CLI/package must pair installer consent with a safe default (`not`) and a runtime interactive settings command (`simple error-report menu` / `spm config error-report`).
- **Self-Installer Idempotence:**
  - Native self-installers (`spk-installer/1`) should silently seed user config with `default_way: not` on first install without blocking unattended pipelines (`--yes`/`--unattended`), and never overwrite or prompt if configuration already exists.

## 4. App Workspace Creation & NPM-Style Package Deploy Workflows
- **Application Scaffolding (`cargo init` / `npm init` / `uv init`):**
  - Separating **binary type** (`cli`, `tui`, `gui`, `service`, `lib`, `plugin`), **argument handling** (`no-arg` minimal startup, `args`, `subcommands`), **UI footprint** (`tui-core` vs full `tui-heavy` vs headless), and **error-reporting capability** (`error_report.support: true|false`) at `spm init` / `spm create` time keeps zero-dependency small binaries minimal (avoiding unintended runtime/incident imports).
- **Interactive Deploy Menu (`npm publish` / `uv publish`):**
  - Developers expect an interactive pre-deploy review loop before publishing immutable artifacts: verify manifest & clean VCS state -> authenticate/check identity -> review target/SemVer bump -> build & SHA-256 pack `.spk` -> local preflight dry-run -> register namespace & publish GitHub Release + registry PR (`simple_registry`).

## 5. Hardware Acceleration Policy: Baseline SIMD vs. Opt-In GPU Offload
- **SIMD Enabled by Default (`simd: true`):**
  - Modern 64-bit targets (`x86_64` SSE2, `aarch64` NEON) guarantee baseline vector ISA support in hardware without loading external kernel drivers, allocating device memory, or changing user privacy/power boundaries. Enabling `simd: true` by default delivers predictable compute speedups while still allowing org or per-app `simd: false` fallback to scalar (`SpkSimdTier.Scalar`) for debugging, constrained sandboxes, or strict portability.
- **GPU Offload Disabled by Default (`gpu_offload: false`) with First-Select Org/App Prompt:**
  - Unlike baseline CPU SIMD, initializing GPU compute/render offload (CUDA, Vulkan, Metal, OpenCL) triggers cold driver probes, shader JIT compilation, VRAM reservations, and elevated battery/thermal draw — and fails noisily on headless containers or CI runners.
  - Therefore `gpu_offload` MUST default strictly to `false` across default config, `spm`, shipped tools, and generated app manifests, while offering a **first-select interactive prompt** (`Keep disabled [default]` / `Enable for this app` / `Enable for entire org` / `Keep disabled for entire org`) once per unconfigured org/app, mirroring the privacy/consent ergonomics of org-grouped error-report configuration.

## References
- Cloudflare Wrangler crash handling & CI default-off behavior (`github.com/cloudflare/workers-sdk`)
- Go Telemetry local-first opt-in design (`go.dev/doc/telemetry`, `donottrack.sh`)
- Deno configuration-explicit error reporting (`docs.deno.com`)
- npm lifecycle script security & TTY/CI handling (`nodejs.org`, `npmjs.com`)
- Simple package & incident baseline: [simple_registry_package_distribution.md](file:///doc/05_design/infra/simple_registry_package_distribution.md), [execution_optimization_long_run_reliability_bug_prevention_2026-12-02.md](file:///doc/03_plan/compiler/optimization/execution_optimization_long_run_reliability_bug_prevention_2026-12-02.md)
