# Linux RC, SDK & SPM Ecosystem Recovery Report — Wave 1

**Date:** 2026-12-20  
**Target branch:** `release/1.0.0`  
**Host:** `thor` (`aarch64-unknown-linux-gnu`)  
**Recovery plan:** [ecosystem_linux_rc_spm_recovery_plan_2026-12-20.md](../../../03_plan/release/1.0.0/ecosystem_linux_rc_spm_recovery_plan_2026-12-20.md)

## 1. Root Causes Identified (2026-12-20 Audit)

1. **`ormastes/simple` currently has `0` GitHub Releases and `0` remote tags**, causing 12 Linux CI / SPM download workflows across 10 repos (`simple`, `simply`, `simple-os`, `simple-caret-suite`, `simple-ide`, `simple-browser`, `simple-erp`, `simple-payment`, `simple-restaurant`, `simple.nvim`) to fail with `ERROR: no attested linux-x86_64 .spk found in ormastes/simple RC releases`. All 8 split ecosystem repos also have `0` GitHub Releases.
2. **`platform-wide-rc.yml` failed 5 consecutive nights** because `SIMPLE_HIR_SHARDING: "0"` caused the per-file worker pool to abort (`error: per-file worker pool refused (hir_workers=0 mir_workers=2, need >= 2)`), and cold-start with 0 RC tags had no seed→Stage2→Stage3 fallback.
3. **`linux-selfhosted-runtime-smoke.yml` (`50598662046`)** failed Stage 2 with `1 file(s) failed to compile`, while `check-stage-log-diagnosable.shs` truncated the `FAILED FILES (1):` block before printing the failing `.spl` path.
4. **Hardcoded deleted RC tags (`rc-1.0.0-rc.{63,75,76}`)** remained in `spk-multiplatform-qualify.yml` and `simpleos-guest-command-owner-check.yml`, and `sdk-release.yml` ran `ubuntu-installers` even when `assemble` failed.

## 2. Merged Wave 1 PRs (4/4 Landed on `release/1.0.0`)

| Lane | Scope | PR | Merge SHA | Summary |
|---|---|---|---|---|
| **R1** | Linux RC sharding deadlock & cold-start bootstrap | [#18864](https://github.com/ormastes/simple/pull/18864) | `3c41c1efaa84ef9d64ad7e327f5535a9236842f` | Removed `SIMPLE_HIR_SHARDING: "0"` overrides in `platform-wide-rc.yml`; added `allow_cold_start_bootstrap` fallback (canonical Stage2→admitted Stage3) in both `linux-aarch64` and `linux-x86_64` producers when 0 RC tags exist; normalized `FILE_WORKERS=auto` in `cross-compile-platform-rc.shs`, `native-platform-rc.shs`, and `cross-compile-platform-tools.shs`. |
| **R2** | Stage-2 `FAILED FILES` diagnostics & CI log upload | [#18861](https://github.com/ormastes/simple/pull/18861) | `4a74b87c2020bc06602ff54f11c4a133f0bd63e2` | Added `print_failed_files_block` (up to 3 leading context lines + 30 lines after `FAILED FILES (`) to `check-stage-log-diagnosable.shs` with 3 new selftests; added `if: failure()` artifact upload in `linux-selfhosted-runtime-smoke.yml`. |
| **R3** | `sdk-release.yml` guard, dynamic RC tags & deploy diagnostics | [#18863](https://github.com/ormastes/simple/pull/18863) | `c9d8ce5c6013e9ce6f6e2361185cb2ba4dcf138d` | Fixed `sdk-release.yml` `ubuntu-installers` `if:` and directory guards + fail-fast empty-release errors in `select`; replaced hardcoded deleted RC tags in `spk-multiplatform-qualify.yml` and `simpleos-guest-command-owner-check.yml` (`darwin-arm64` Mach-O) with dynamic resolution; improved empty-release diagnostics in `deploy-gh-rc-local.shs`. |
| **R4** | SPM Linux download resilience, spec & recovery plan | [#18865](https://github.com/ormastes/simple/pull/18865) | `51eaee59e14cba85461706ead228dcc4fe7b5264` | Added `canonical_ecosystem_repo_ids()`, `ecosystem_release_asset_hint()`, and `format_missing_ecosystem_release_diagnostic()` in `ecosystem_repos.spl`; enhanced `check-round-robin-build-test-spm.shs` diagnostics & SDN receipts (cleanly merged with `#18860`); added `linux_download_fallback_spec.spl` and recovery plan doc. |

## 3. Verification Receipts

| Check / Spec | Lane | Result |
|---|---|---|
| `cross-compile-platform-rc.shs --selftest`, `native-platform-rc.shs --selftest`, `cross-compile-platform-tools.shs --selftest` | R1 | **3/3 PASS** |
| `platform-wide-rc.yml` YAML syntax | R1 | **OK (8 jobs)** |
| `check-stage-log-diagnosable.shs --selftest` | R2 | **PASS — 38 selftest fixture(s), 0 failed** |
| `linux-selfhosted-runtime-smoke.yml` YAML syntax | R2 | **OK** |
| `deploy-gh-rc-local.shs --selftest` | R3 | **PASS** |
| `sdk-release.yml`, `spk-multiplatform-qualify.yml`, `simpleos-guest-command-owner-check.yml` YAML syntax | R3 | **3/3 OK** |
| `test/01_unit/app/spm/ecosystem_download_spec.spl` (**seed-interpreter diagnostic on `thor`, MC/DC absent**) | R4 | **6/6 PASS** |
| `test/01_unit/app/spm/linux_download_fallback_spec.spl` (**seed-interpreter diagnostic on `thor`, MC/DC absent**) | R4 | **4/4 PASS** |
| `check-round-robin-build-test-spm.shs --selftest` (post-merge `#18860`) | R4 | **PASS** |
| `sh scripts/check/check-primitive-api-added.shs --changed origin/release/1.0.0..HEAD` | R4 | **PASS (0 public primitives added)** |
| `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0` | Closure | **PASS — 16 pack(s) `UP_TO_DATE`, `rebuild=0`, `relink_only=0`, `version_bump_required=0`** |
| `find doc/06_spec -name '*_spec.spl' | wc -l` | Closure | **`0`** |
| `sh scripts/audit/direct-env-runtime-guard.shs --working` | Closure | **`STATUS: PASS`** |

## 4. Wave 2 — Release Publication Sequence (Awaiting Explicit Approval)

No GitHub Release tags were created and no publish workflows were dispatched in Wave 1. To unblock all 9 downstream repos and refresh local `thor` binaries:

```bash
# 1. Cold-start publish fresh Linux RC compiler + trigger Tools/MCP RC
env -u GITHUB_TOKEN -u GH_TOKEN gh workflow run platform-wide-rc.yml \
  --repo ormastes/simple --ref release/1.0.0 \
  -f platforms=linux-x86_64,linux-aarch64 \
  -f allow_cold_start_bootstrap=true \
  -f publish=true \
  -f trigger_tools_rc=true

# 2. After RC + Tools publish succeed, assemble and qualify Linux SDK + Ubuntu .deb/SPM candidates
env -u GITHUB_TOKEN -u GH_TOKEN gh workflow run sdk-release.yml \
  --repo ormastes/simple --ref release/1.0.0 \
  -f platforms=linux-x86_64,linux-aarch64 \
  -f variant=release -f channel=rc -f publish=true

# 3. Re-run CI on simply and the 8 split ecosystem repos (simple-os, simple-caret-suite,
#    simple-ide, simple-browser, simple-erp, simple-payment, simple-restaurant, simple.nvim)

# 4. Refresh local pure-Simple binaries on thor
sh scripts/release/deploy-gh-rc-local.shs
```

## 5. Honest Caveats & Follow-Ups
- **Local `thor` seed limitation:** Read-only `bin/local/simple check src/app/spm` exited `1` (`unknown command 'run'`) because `bin/local/simple` is the Rust bootstrap seed; a pure-Simple runtime from Wave 2 is needed for a full type-check of `src/app/spm`.
- **`src/app/spm/cmd_install.spl` follow-up:** Wiring `format_missing_ecosystem_release_diagnostic()` directly into `--binary-only` error output remains a small follow-up outside R4's owned files.
- **`config/bootstrap/windows-msvc.sdn`:** Still references deleted `rc-1.0.0-rc.75`/`rc-1.0.0-rc.71` (Windows-only, outside Linux Wave 1).
