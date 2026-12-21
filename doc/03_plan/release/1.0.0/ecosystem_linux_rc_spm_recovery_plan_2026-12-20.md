# Ecosystem Linux RC & SPM Recovery Plan (2026-12-20)

- **Date:** 2026-12-20
- **Target Branch:** `release/1.0.0`
- **Lane:** R4 — SPM Linux Download Resilience, Regression Specs & Ecosystem Recovery Plan Doc
- **Status:** Wave 1 code/workflow recovery in progress; Wave 2 release publication pending

---

## 1. Executive Summary

On 2026-12-20, an audit across `ormastes/simple`, `ormastes/simply`, and all 8 split ecosystem repositories identified **10 affected repositories** with **12 core failing Linux CI workflows** (plus **2 upstream Linux RC/smoke runs** on `ormastes/simple` — 14 workflow run IDs total). The common root failure is that **zero GitHub Releases/tags are currently published** on `ormastes/simple` and `ormastes/simple-*`, compounded by a `SIMPLE_HIR_SHARDING: "0"` deadlock in `platform-wide-rc.yml`, blind truncation in `check-stage-log-diagnosable.shs`, hardcoded references to deleted RC tags, and an `sdk-release.yml` `ubuntu-installers` cascade.

---

## 2. 2026-12-20 Audit Table — Affected Repositories & Failing Linux CI Workflows

| # | Repository | Workflow / Lane | Run ID | Category | Primary Failure / Notes |
|---|------------|-----------------|--------|----------|-------------------------|
| 1 | `ormastes/simple` | `CI Round-Robin Precheck` | `50615224118` | Core failing (1/12) | Cannot resolve prebuilt Linux RC compiler; `deploy-gh-rc-local.shs` failure was swallowed before emitting structured receipt |
| 1 | `ormastes/simple` | `Whole Test Lanes` | `50617468649` | Core failing (2/12) | Blocked by missing published Linux RC artifacts / stale tag references |
| 1 | `ormastes/simple` | `sdk-release` | `50587029481` | Core failing (3/12) | `ubuntu-installers` cascade fails without upstream compiler & tools RC assets |
| 1 | `ormastes/simple` | `platform-wide-rc` | `50536508980` | Upstream RC (+1) | Deadlocked by `SIMPLE_HIR_SHARDING: "0"` and masked by `check-stage-log-diagnosable.shs` truncation |
| 1 | `ormastes/simple` | `linux-selfhosted-runtime-smoke` | `50598662046` | Upstream smoke (+2) | Fails against missing/unpublished Linux self-hosted runtime RC baseline |
| 2 | `ormastes/simply` | Linux CI | `50593093366` | Core failing (4/12) | Cannot fetch published Linux `ormastes/simple` RC / hardcoded deleted RC tag |
| 3 | `ormastes/simple-os` | Linux CI | `50617392590` | Core failing (5/12) | Zero published releases on `ormastes/simple` and `ormastes/simple-os` |
| 4 | `ormastes/simple-caret-suite` | Linux CI | `50598103905` | Core failing (6/12) | Zero published releases (`supports_noarch_spk: false`, requires Linux `.tar.gz`) |
| 5 | `ormastes/simple-ide` | Linux CI | `50598093894` | Core failing (7/12) | Zero published releases (`supports_noarch_spk: false`, requires Linux `.tar.gz`) |
| 6 | `ormastes/simple-browser` | Linux CI | `50610063417` | Core failing (8/12) | Zero published releases (`supports_noarch_spk: false`, requires Linux `.tar.gz`) |
| 7 | `ormastes/simple-erp` | Linux CI | `50598140947` | Core failing (9/12) | Zero published releases (`supports_noarch_spk: true`, accepts Linux `.tar.gz` or `-noarch.spk`) |
| 8 | `ormastes/simple-payment` | Linux CI | `50598163890` | Core failing (10/12) | Zero published releases (`supports_noarch_spk: true`, accepts Linux `.tar.gz` or `-noarch.spk`) |
| 9 | `ormastes/simple-restaurant` | Linux CI | `50598093363` | Core failing (11/12) | Zero published releases (`supports_noarch_spk: true`, accepts Linux `.tar.gz` or `-noarch.spk`) |
| 10 | `ormastes/simple.nvim` | Linux CI | `50616751224` | Core failing (12/12) | Zero published releases (`supports_noarch_spk: true`, accepts Linux `.tar.gz` or `-noarch.spk`) |

---

## 3. Root Causes

1. **Zero Published Releases / Tags Across `ormastes/simple` and `ormastes/simple-*`**
   - GitHub Releases API returns `[]` for `ormastes/simple` and sibling split repositories.
   - `spm install <pkg> --binary-only` fails closed as designed, while default `spm install <pkg>` falls back to cloning Git `main`.
   - `deploy-gh-rc-local.shs` and CI workflows expecting prebuilt Linux RC artifacts fail immediately when zero tags exist.
2. **`SIMPLE_HIR_SHARDING: "0"` Deadlock in `platform-wide-rc.yml`**
   - Prevents the canonical Linux self-hosted RC build from completing and publishing fresh compiler/runtime binaries (run `50536508980`).
3. **Blind Truncation in `check-stage-log-diagnosable.shs`**
   - Drops actionable compiler/runtime error lines when stage logs fail, delaying root-cause triage across Linux RC and smoke runs.
4. **Hardcoded Deleted RC Tags**
   - Downstream scripts/workflows pinning deleted RC tags fail even before release fallback or discovery runs.
5. **`sdk-release.yml` `ubuntu-installers` Cascade**
   - Installer packaging (`50587029481`) depends on upstream Linux compiler and tools RC release assets; missing RC assets cause cascading installer failures.
6. **SPM & Round-Robin Diagnostic Gaps (Audited in R4)**
   - In `scripts/ci/check-round-robin-build-test-spm.shs`, `resolve_compiler()` discarded `deploy-gh-rc-local.shs` stderr (`>/dev/null 2>&1`) and exited via `set -eu` without emitting a structured SDN receipt when `ormastes/simple` had 0 published releases.
   - `run_spm_download_check()` logged raw tail output without classifying `no_published_releases` vs `missing_linux_asset` vs network/crash failures in the SDN receipt.
   - In `src/app/spm/ecosystem_repos.spl`, `format_missing_ecosystem_release_diagnostic()` and `ecosystem_release_asset_hint()` were added so callers can emit repo slug, target platform (`linux-x86_64` / `linux-aarch64`), expected `.tar.gz`/`-noarch.spk` assets, and explicit Git source fallback instructions (`spm install <id> --source`).
   - **Follow-up outside R4 ownership:** `src/app/spm/cmd_install.spl` and `src/app/pkg/tools_gh.spl` were not edited in Lane R4 (strictly outside owned files). Currently `tools_gh.spl` names the archive prefix, platform, and repo slug on empty/missing-Linux releases, and `cmd_install.spl` prints the Git source fallback only on non-`--binary-only` runs. A small follow-up PR should wire `format_missing_ecosystem_release_diagnostic()` directly into `cmd_install.spl`'s `--binary-only` error path.

---

## 4. Split Ecosystem SPM Linux Asset Matrix

| Ecosystem ID | Canonical `gh_repo` | Default Branch | `supports_noarch_spk` | Accepted Linux Assets (`linux-x86_64`, `linux-aarch64`) |
|--------------|---------------------|----------------|-----------------------|-------------------------------------------------------|
| `simple-restaurant` | `ormastes/simple-restaurant` | `main` | `true` | `simple-restaurant-<ver>-<plat>.tar.gz` or `simple-restaurant-<ver>-noarch.spk` |
| `simple-payment` | `ormastes/simple-payment` | `main` | `true` | `simple-payment-<ver>-<plat>.tar.gz` or `simple-payment-<ver>-noarch.spk` |
| `simple.nvim` | `ormastes/simple.nvim` | `main` | `true` | `simple.nvim-<ver>-<plat>.tar.gz` or `simple.nvim-<ver>-noarch.spk` |
| `simple-erp` | `ormastes/simple-erp` | `main` | `true` | `simple-erp-<ver>-<plat>.tar.gz` or `simple-erp-<ver>-noarch.spk` |
| `simple-browser` | `ormastes/simple-browser` | `main` | `false` | `simple-browser-<ver>-<plat>.tar.gz` |
| `simple-caret-suite` | `ormastes/simple-caret-suite` | `main` | `false` | `simple-caret-suite-<ver>-<plat>.tar.gz` |
| `simple-ide` | `ormastes/simple-ide` | `main` | `false` | `simple-ide-<ver>-<plat>.tar.gz` |
| `simple-os` | `ormastes/simple-os` | `main` | `true` | `simple-os-<ver>-<plat>.tar.gz` or `simple-os-<ver>-noarch.spk` |

---

## 5. Wave 1 — Code & Workflow Fixes (Lanes R1–R4)

| Lane | Scope | Key Outcome |
|------|-------|-------------|
| **R1** | `platform-wide-rc.yml` & `check-stage-log-diagnosable.shs` | Remove `SIMPLE_HIR_SHARDING: "0"` deadlock; preserve actionable failure lines instead of blind truncation. |
| **R2** | Stale RC tag cleanup & Linux self-hosted smoke | Eliminate hardcoded references to deleted RC tags; unblock `linux-selfhosted-runtime-smoke` baseline resolution. |
| **R3** | `sdk-release.yml` / `ubuntu-installers` resilience | Clear diagnostic gating when upstream compiler/tools RCs are absent; eliminate silent cascade failures. |
| **R4** | `ecosystem_repos.spl`, `check-round-robin-build-test-spm.shs`, `linux_download_fallback_spec.spl`, this plan | Canonical 8-repo resolution & Linux (`x86_64`/`aarch64`) regression spec; structured SDN receipt (`compiler_release_status`, `compiler_diagnostic`, `spm_diagnostics`) on zero-release and missing-Linux-asset failures; actionable Git source fallback hints (`--source`, `--branch=<branch>`). |

**Verification discipline for R4:** All `bin/local/simple test` executions in Lane R4 are labeled honestly as **seed-interpreter diagnostic on `thor`, MC/DC absent** until full self-hosted Linux RC binaries are republished in Wave 2.

---

## 6. Wave 2 — Release Publication & CI Recovery Sequence

Execute strictly in order **after** all Wave 1 PRs (R1–R4) are merged to `release/1.0.0` (no tags or publish workflows dispatched during Wave 1):

1. **`platform-wide-rc.yml`**
   - Dispatch/run compiler & runtime RC build for Linux (`linux-x86_64` and `linux-aarch64`).
   - Verify published release assets and `.sha256` sidecars exist on `ormastes/simple`.
2. **`platform-wide-tools-rc.yml`**
   - Publish pure-Simple tools RC (`simple_build_runner`, `simple_test_runner`, MCP/LSP bundles) backed by the Step 1 RC compiler.
3. **`sdk-release.yml`**
   - Build and publish SDK + `ubuntu-installers` packages consuming Steps 1–2.
   - Confirm `ubuntu-installers` passes without cascade failures.
4. **Re-run CI on `ormastes/simply` and the 8 Split Ecosystem Repos**
   - Re-run Linux CI on:
     - `ormastes/simply`
     - `ormastes/simple-os`
     - `ormastes/simple-caret-suite`
     - `ormastes/simple-ide`
     - `ormastes/simple-browser`
     - `ormastes/simple-erp`
     - `ormastes/simple-payment`
     - `ormastes/simple-restaurant`
     - `ormastes/simple.nvim`
   - Re-run `CI Round-Robin Precheck`, `Whole Test Lanes`, and `linux-selfhosted-runtime-smoke` on `ormastes/simple`.
5. **Local Pure-Simple Deployment**
   - Run `sh scripts/release/deploy-gh-rc-local.shs` on developer/build hosts to SHA-256-verify and install pure-Simple `simple`, `simple_build_runner`, and `simple_test_runner` into `bin/release/<triple>/`.

---

## 7. Exit Criteria

- All Wave 1 PRs (R1–R4) merged to `release/1.0.0` with green unit/selftest/guard/Carbon checks.
- Wave 2 Steps 1–3 published and verified with SHA-256 sidecars on `ormastes/simple`.
- All 12 core failing workflows + 2 upstream Linux RC/smoke runs turn green (or have explicit, non-truncated diagnostic receipts).
- `sh scripts/release/deploy-gh-rc-local.shs` deploys verified pure-Simple binaries into `bin/release/<triple>/` without fallback to bootstrap seed.
