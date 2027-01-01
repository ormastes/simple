# macOS SDK CI Generation Plan (`darwin-arm64` Stable + `darwin-x86_64` Experimental)

Date: 2027-01-01
Target Branch: `release/1.0.0` (baseline `1888db3bc6`)
Contract: `config/release/downloads_contract_v1.sdn` (`simple-downloads-v1`)
Primary Workflow: `.github/workflows/sdk-release.yml`
Supporting Workflows: `.github/workflows/release.yml`, `.github/workflows/macos-arm64-p4-ci.yml`

---

## 1. Goal

Make GitHub Actions reliably assemble, clean-install qualify, package (`.spk` + `.pkg`), manifest, and promote the **Simple Developer SDK for macOS** on `release/1.0.0`:

- **Stable (CI-blocking):** `darwin-arm64` (`aarch64-apple-darwin`, Mach-O, `macos-15`)
- **Experimental (non-blocking):** `darwin-x86_64` (`x86_64-apple-darwin`, Mach-O, `macos-15-intel` or cross-arch on `macos-15`)

Deliverables per macOS platform under `simple-downloads-v1`:
1. `simple-sdk-<version>-<platform>.spk` + `.sha256`
2. `simple-sdk-<version>-<platform>.pkg` + `.sha256` (signed & notarized on `channel=stable`)
3. `simple-spm-<version>-<platform>.pkg` + `.sha256` (standalone SPM installer, signed & notarized on `channel=stable`)
4. `qualification_summary.sdn` proving all 6 required SDK gates (`identity_cli`, `spm_install`, `scv_build_runner`, `native_interp_loader`, `test_runner_sspec`, `artifact_compat`)
5. Immutable `simple-downloads-v1.sdn` + `simple-downloads-index-v1.sdn` entries with read-back SHA-256 verification

---

## 2. Current State & Audited CI Gaps

Audit of `.github/workflows/sdk-release.yml` on `release/1.0.0` (`1888db3bc6`) and live GitHub Releases (`rc-1.0.0-rc.88`, `rc-1.0.0-rc.89`, `tools-1.0.0-rc.92`, `sdk-1.0.0-rc.1`):

| # | Gap | Exact Location / Evidence | Impact |
|---|---|---|---|
| G1 | `darwin-arm64` excluded from `compiler-smoke` pre-flight | `.github/workflows/sdk-release.yml:321-330, 391-395` (`# macOS is not covered`, `runners` map omits `darwin-arm64`) | Broken macOS compiler RCs fail late during 60–90 min assembly instead of failing fast in pre-flight. |
| G2 | No cold-build compiler fallback for `darwin-arm64` on `channel=rc` | `.github/workflows/sdk-release.yml:628-645, 920-995` (cold fallback only checks `windows-x86_64-msvc`) | When a compiler RC tag lacks a non-seed `darwin-arm64` SPK (e.g., `rc-1.0.0-rc.89` has 0 darwin assets; newest is 5-day-old `rc-1.0.0-rc.88`), `assemble` aborts immediately instead of cold-building Stage 2 from the pinned `target_commit`. |
| G3 | `darwin-x86_64` triple bug & runner mismatch | `.github/workflows/sdk-release.yml:241, 256-258, 569, 1057` | Line 569 sets `TRIPLE="aarch64-apple-darwin"` for `darwin-x86_64` (must be `x86_64-apple-darwin`), and `install-and-qualify` runs on `macos-15` (arm64) rather than `macos-15-intel` (contrast `.github/workflows/release.yml:104`). |
| G4 | No scheduled or dedicated macOS SDK CI entrypoint | `.github/workflows/sdk-release.yml:16-21` (`workflow_dispatch` only, default `linux-x86_64`) | macOS SDK assembly & qualification never run automatically on `release/1.0.0` cadence or nightly; regressions sit undetected until manual dispatch. |
| G5 | Missing `darwin-arm64` tools RC + uncached LLVM/tools rebuilds | `tools-1.0.0-rc.92` has no `simple-tools-*-darwin-arm64.tar.gz`; `sdk-release.yml:1084` builds on 3-vCPU `macos-15` | Every macOS SDK run rebuilds all required SDK tools + C runtime + backends cold, risking timeout or RSS exhaustion on 14 GiB `macos-15` runners. |
| G6 | `.pkg` signing gate naming & missing clean `.pkg` install verification | `.github/workflows/sdk-release.yml:1945-1975, 2277-2285` | Unsigned macOS `.pkg` skip on `channel=stable` reuses the Windows-named flag `skip_unsigned_msi_on_stable`, and `macos-installers` only checks `pkgutil --payload-files` without verifying extracted payload layout (`pkgutil --expand-full` + `simple --version` / `spm --version` smoke). |
| G7 | Runner memory/build-mode guardrails on `macos-15` (14 GiB RAM) | `.github/workflows/sdk-release.yml:1081-1105` | Must explicitly pin default `file -> obj` compilation (forbidding phased HIR/MIR/OBJ), cap `threads=2` (or `3` with serialized linking `SIMPLE_RELEASE_LINK_JOBS=1` / `SIMPLE_RELEASE_LINK_THREADS=1`), and cache Homebrew LLVM + frontend/HIR artifacts. |

---

## 3. Implementation Plan (Phased)

### Phase 1 — Fix macOS Correctness & Pre-Flight in `.github/workflows/sdk-release.yml`
1. **Fix `darwin-x86_64` target triple (`sdk-release.yml:569`):**
   - Change `darwin-x86_64) TRIPLE="aarch64-apple-darwin" ;;` to `darwin-x86_64) TRIPLE="x86_64-apple-darwin" ;;`.
   - Route `darwin-x86_64` `install-and-qualify` runner to `macos-15-intel` (matching `.github/workflows/release.yml:104`, keeping `tier="experimental"` and `may_fail=true`).
2. **Add `darwin-arm64` to `compiler-smoke` (`sdk-release.yml:321-415`):**
   - Add `"darwin-arm64": "macos-15"` to `runners` in the `SMOKE_JSON` generator.
   - Add `darwin-arm64) triple=aarch64-apple-darwin ;;` to the `compiler-smoke` shell switch and install/bind Homebrew LLVM + Xcode CLT (`DEVELOPER_DIR=/Library/Developer/CommandLineTools`) before running `scripts/release/compiler-native-smoke.shs`.
3. **Add `darwin-arm64` cold compiler fallback for `channel=rc` (`sdk-release.yml:628-645, 920-995`):**
   - Mirror the `windows-x86_64-msvc` cold fallback so when `simple_rc_tag` lacks a non-seed `darwin-arm64` SPK on `channel=rc`, `assemble` builds Stage 2 (`aarch64-apple-darwin`) from `target_commit` using cached Rust bootstrap (`actions/cache`, `cargo -j 2`) and strict default `file -> obj` mode, then feeds the built compiler into `scripts/release/native-platform-rc.shs` and `scripts/release/assemble-sdk-spk.shs`.
   - On `channel=stable`, keep fail-closed behavior (require an admitted non-seed `darwin-arm64` compiler SPK from `simple_rc_tag`).

### Phase 2 — Speed Up & Harden `macos-15` SDK Assembly and Qualification
1. **Toolchain & build caching (`sdk-release.yml` `assemble` + `install-and-qualify`):**
   - Cache Homebrew LLVM (`llvm` formula prefix) and `build/platform-tools/cache-darwin-arm64` keyed on `runner.os`, `runner.arch`, LLVM version, and `src/compiler/` + `src/runtime/` hashes.
   - Enforce `file -> obj` build defaults (`SIMPLE_RELEASE_LINK_JOBS=1`, `SIMPLE_RELEASE_LINK_THREADS=1`, `threads=2` during cold fallback / `3` when compiler SPK is prebuilt, never phased HIR/MIR/OBJ).
2. **Publish `simple-tools-*-darwin-arm64.tar.gz` from tools RC workflow:**
   - Ensure the `tools-*` RC workflow builds and attaches `simple-tools-<ver>-darwin-arm64.tar.gz` + `.sha256` (containing `simple_build_runner`, `simple_test_runner`, `spm`, `scv`, `simple-lsp`) so `sdk-release.yml` reuses verified prebuilt tools instead of rebuilding them every SDK run.
3. **Expand `macos-installers` verification & clean flag naming (`sdk-release.yml:1844-2010, 2252-2295`):**
   - Add an alias/unified boolean `skip_unsigned_installers_on_stable` (preserving `skip_unsigned_msi_on_stable` for backwards compatibility) so macOS `.pkg` policy is not governed by a Windows-only input name.
   - After `pkgbuild` / `scripts/release/build-macos-spm-pkg.shs`, expand each `.pkg` with `pkgutil --expand-full` into a scratch root, assert expected `/usr/local/bin/simple`, `/usr/local/bin/spm`, and stdlib layout, and run `<expanded>/.../simple --version` and `spm --version` natively on `macos-15`.
   - When `MACOS_TEAM_ID`, `MACOS_INSTALLER_IDENTITY`, and `MACOS_NOTARY_PROFILE` secrets are configured, run `productsign` + `xcrun notarytool submit --wait` + `xcrun stapler staple` + `spctl --assess --type install` and record `signing_status: signed`; otherwise record `signing_status: unsigned` (allowed on `channel=rc`, refused on `channel=stable` unless explicitly skipped).

### Phase 3 — Dedicated macOS SDK CI Workflow (`.github/workflows/macos-sdk-ci.yml`)
Add a focused, low-noise macOS SDK CI workflow (`.github/workflows/macos-sdk-ci.yml`) that delegates to `.github/workflows/sdk-release.yml` (or reuses the exact same `scripts/release/` entrypoints without duplicating logic):
- **Triggers:**
  - `workflow_dispatch` (inputs: `simple_rc_tag`, `tools_rc_tag`, `platforms` defaulting to `darwin-arm64`, `variant` `release`/`debug`, `publish` defaulting to `false`)
  - `schedule` (nightly on `release/1.0.0`, dry-run `publish=false`, `platforms=darwin-arm64`, resolving the newest admitted `darwin-arm64` compiler RC tag)
  - Optional path-filtered `pull_request` on `release/1.0.0` when `.github/workflows/sdk-release.yml`, `scripts/release/*sdk*`, `scripts/release/*macos*`, or `config/release/downloads_contract_v1.sdn` change (runs `select` + release script selftests + `darwin-arm64` `compiler-smoke`)
- **Concurrency:** `group: macos-sdk-ci-${{ github.ref }}` with `cancel-in-progress: true` for dry runs (never cancels `publish=true`).
- **Artifacts:** Uploads `sdk-spk-darwin-arm64`, `sdk-qualify-darwin-arm64`, `macos-sdk-and-spm-pkg-candidates`, and `downloads-manifest` for 14 days.

---

## 4. Verification & Acceptance Criteria

1. **Workflow & script contract validation (local + CI):**
   - `actionlint` / YAML schema validation passes on `.github/workflows/sdk-release.yml` and `.github/workflows/macos-sdk-ci.yml`.
   - `scripts/release/assemble-sdk-spk.shs`, `scripts/release/qualify-sdk-install.shs`, `scripts/release/build-macos-spm-pkg.shs`, and `scripts/release/validate-downloads-manifest.shs` selftests pass.
2. **Dry-run CI qualification on `release/1.0.0` (`publish=false`):**
   - Dispatch `sdk-release.yml` with `platforms=darwin-arm64`, `channel=rc`, `variant=release`, `publish=false`:
     - `compiler-smoke (darwin-arm64)` PASS
     - `assemble (darwin-arm64)` PASS (produces `simple-sdk-<ver>-darwin-arm64.spk` + `.sha256`, default `file -> obj`, bounded RSS)
     - `install-and-qualify (darwin-arm64)` PASS (all 6 `downloads_contract_v1.sdn` gates green)
     - `macos-installers` PASS (`simple-sdk-<ver>-darwin-arm64.pkg` + `simple-spm-<ver>-darwin-arm64.pkg` built, expanded, and smoke-executed)
     - `build-manifest` PASS (`validate-downloads-manifest.shs` green with `darwin-arm64` state `qualified`)
3. **Experimental Intel dry-run (`platforms=darwin-x86_64`, `publish=false`):**
   - Resolves `TRIPLE=x86_64-apple-darwin` cleanly and runs qualification on `macos-15-intel` without blocking `darwin-arm64`.
4. **RC / Stable promotion (`publish=true`):**
   - Promotes immutable `sdk-<ver>` release with verified `.spk`, `.pkg`, `.sha256`, and `simple-downloads-v1.sdn` read-back SHA-256 check; blocks unsigned `.pkg` on `channel=stable` until Apple Developer signing/notarization secrets are provisioned.

---

## 5. Rollout Order

| Step | Scope | Owner / Lane | Est. Effort |
|---|---|---|---|
| 1 | Phase 1: Fix `darwin-x86_64` triple, add `darwin-arm64` to `compiler-smoke`, add `rc` cold compiler fallback in `.github/workflows/sdk-release.yml` | CI / Release lane | 1 PR |
| 2 | Phase 2: Add `macos-15` LLVM/tools caching, `.pkg` expand-and-smoke check, `skip_unsigned_installers_on_stable` input, and `darwin-arm64` tools RC publishing | CI / Release lane | 1–2 PRs |
| 3 | Phase 3: Add `.github/workflows/macos-sdk-ci.yml` nightly/dispatch workflow and run live `darwin-arm64` dry-run verification on `release/1.0.0` | CI / Release lane | 1 PR |
| 4 | Provision `MACOS_TEAM_ID`, `MACOS_INSTALLER_IDENTITY`, `MACOS_NOTARY_PROFILE` GitHub secrets and run signed+notarized `channel=stable` dry-run + promotion | Repo admin + Release lane | Secret setup + 1 run |
