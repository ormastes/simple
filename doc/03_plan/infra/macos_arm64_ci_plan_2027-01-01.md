# Simple CI on Apple Silicon (`aarch64-apple-darwin`)

Date: 2027-01-01 (KST)
Target Branch: `release/1.0.0`
Protected Policy Config: `config/ci/macos_arm64_ci.sdn`
Shared Entry Point: `scripts/ci/macos-arm64-ci.shs`
Workflows: `.github/workflows/macos-arm64-ci.yml`, `.github/workflows/macos-arm64-p4-ci.yml`, `.github/workflows/platform-wide-rc.yml`, `.github/workflows/rr-remote-build.yml`, `.github/workflows/sdk-release.yml`

---

## 1. Architecture & Scope

- Target triple: `aarch64-apple-darwin` only (`platform: darwin-arm64`, `arch: arm64`, native non-Rosetta execution).
- Protected deployment target: `15.0` read from `config/ci/macos_arm64_ci.sdn` via `sh scripts/ci/macos-arm64-ci.shs policy-deployment-target` (never derived from `xcrun --sdk macosx --show-sdk-version`).
- Both GitHub-hosted `macos-15` runners and qualified local Apple Silicon Macs (Mac Studio protected-ref workers) invoke `scripts/ci/macos-arm64-ci.shs` and produce identical SDN receipts.
- Public and fork PRs run exclusively on hosted `macos-15` (and only when `select-pr` matches an explicit Darwin ownership rule; portable PRs select `0` Mac jobs and keep Linux lint in the common Linux receipt).
- Protected refs (`main_mac_1`, `release_mac_1`) run hosted-first with qualified local Apple Silicon Macs handling protected overflow and physical-hardware diagnostics (`metal_hardware`, `physical_display`, `apple_codesign`).
- Release `debug` and `release` variants execute sequentially under bounded memory and serialized linking (`SIMPLE_LINK_THREADS=1`, `SIMPLE_RELEASE_LINK_JOBS=1`, `SIMPLE_RELEASE_LINK_THREADS=1`).

## 2. Named Slots & Capacity Budgets

| Slot | Eligible Workers | Concurrency / Deadline | Notes |
|---|---|---|---|
| `pr_mac_1`, `pr_mac_2` | `hosted_macos_15` | 10 min job (`480s` inner + `120s` receipt/cleanup) | Explicit Darwin ownership only; public/fork PRs refused on local Macs |
| `main_mac_1` | `hosted_macos_15`, `local_mac_protected` | 10 min warm shard | Protected `main` / `release/*` exact eligible commit |
| `release_mac_1` | `hosted_macos_15`, `local_mac_protected` | Sequential `debug` then `release` | Separate signed/Simply receipts per variant; newer tag fences older tag |
| `shared_spare_1`, `shared_spare_2` | `hosted_macos_15` | Borrow at most 1 spare (Free plan cap 5 macOS / 20 global) | Coordinator lease against global limit |

## 3. Cache Sets, Signing, and Simply Status

- Four logical cache sets: `main_1`, `main_2`, `release_1`, `release_2` (`toolchain_runtime`, `debug_objects`, `release_objects`, `test_inventory`), content-addressed blob deduplication, digest-bound keys (`target`, `profile`, `effective_toolchain`, `deployment_min`, `dependencies`, `source_inputs`), atomic generation pointer advance only after full manifest and SHA-256 validation (partial commits preserve prior complete generation).
- Signing: SCI/KMS `sci-sign-v1` check + separate Apple Developer ID credential path; unavailable required signer leaves candidate `waiting_signer` (exit 3) without promoting; older tag after newer tag is fenced (`superseded_stale_tag`).
- Simply: idempotent `simple.ci.simply_receipt.v1` per `(tag, sha, target, variant)`; retries resolve to a single update (`idempotent_noop`).

## 4. Local Mac Studio Baseline Inventory & Selftest Evidence (2027-01-01)

Executed on local Apple Silicon Mac Studio (`worker_id: mac-studio-m5max`):
- OS: `macOS 27.2 (26B123)`, `SDK 27.3`, `policy_deployment_target: 15.0`
- Hardware: `Apple M5 Max`, `18` cores, `48.0 GiB` RAM, `94,133 MiB` temp SSD free, `rosetta_translated: 0`, `unprivileged_account: 1`
- Toolchain: `Homebrew clang version 23.1.8`, `Homebrew LLD 23.1.8`, `effective_toolchain_digest: a238b6b106e5f87e93d6aa413e6aaa5563d4355e40226d41779e6ffa15f12d32`
- Capabilities detected: `darwin_sdk_loader,metal_hardware,physical_display`
- `sh scripts/ci/macos-arm64-ci.shs --selftest`: **46 passed, 0 failed** covering Cutover 1 (PR selector + deadline timeout), Cutover 2 (native `arm64` Mach-O `minos <= 15.0` + hosted/local receipt comparator), Cutover 3 (sequential tagged `debug`/`release` + newer-tag fencing), and Cutover 4 (stale lock recovery, launchd plist, partial cache preservation, signer timeout `waiting_signer`, idempotent retry, RAM/disk capacity guard).
- `sh scripts/ci/rr/common-tests.shs <dir> aarch64-apple-darwin --darwin-minos 15.0 --darwin-link-smoke clang`: **PASS** (`macho aarch64`, `minos=15.0 <= 15.0`, `DARWIN_ARM64_LINK_SMOKE_OK`).

## 5. Remaining Live Execution Gates Before Production Rollout

1. **DONE (2027-01-01):** Live GitHub Actions `macos-15` execution of `.github/workflows/macos-arm64-ci.yml` (`#53086888796`, `slot=main_mac_1`, `variant=both`, `cache_set=main_1`, `headSha=d3abd323e0c1`): `success` in `2m02s` (`Apple M1 (Virtual)`, 3 cores, 7.0 GiB RAM, `macOS 15.8.3`, `Xcode 16.4`, `MacOSX15.5.sdk`, `policy_deployment_target: 15.0`, `debug` 21s + `release` 23s).
2. **DONE (2027-01-01):** Live hosted `macos-15` vs local Mac Studio M5 Max `compare-receipts` check on exact commit `d3abd323e0c1`: `status: parity_pass` for both `debug` and `release` (identical `arm64`, `minos=15.0`, `/usr/lib/libSystem.B.dylib`, 46/46 selftests + smoke; reproducibility finding recorded for Apple clang 17.0.0/SDK 15.5 vs Homebrew clang 23.1.8/SDK 27.3).
3. **In flight:** Live `release_mac_1` Cutover 3/4 dry-run (`#53095757188`, `tag=v1.0.2-rc.1`, `variant=both`, `cache_set=release_1`) verifying sequential `debug`/`release` + `waiting_signer`.
4. **Pending secrets:** Live SCI/KMS `sci-sign-v1` endpoint and Apple Developer ID signing/notarization secrets provisioning before enabling automatic release promotion.

---

## 6. macOS Developer SDK Assembly, Qualification & `.pkg` Promotion (`.github/workflows/sdk-release.yml`)

*Merged from `macos_sdk_ci_plan_2027-01-01.md` into the shared macOS CI plan so SDK assembly reuses the same `macos-15` policy (`policy_deployment_target: 15.0`), `release_mac_1` slot discipline, `release_1`/`release_2` cache sets, and Apple Developer ID signing/notarization path instead of introducing a duplicate workflow.*

### 6.1 Deliverables (`config/release/downloads_contract_v1.sdn`, `simple-downloads-v1`)

- **Stable (CI-blocking):** `darwin-arm64` (`aarch64-apple-darwin`, Mach-O, hosted `macos-15` — measured live at Apple M1 Virtual, 3 cores, **7.0 GiB RAM**, `macos-15.8.3`, `MacOSX15.5.sdk`, `minos=15.0` in run `#53086888796`)
- **Experimental (non-blocking):** `darwin-x86_64` (`x86_64-apple-darwin`, Mach-O, `macos-15-intel`)
- **Per-platform artifacts:** `simple-sdk-<version>-<platform>.spk` (+ `.sha256`), `simple-sdk-<version>-<platform>.pkg` (+ `.sha256`), `simple-spm-<version>-<platform>.pkg` (+ `.sha256`), `qualification_summary.sdn` (all 6 gates: `identity_cli`, `spm_install`, `scv_build_runner`, `native_interp_loader`, `test_runner_sspec`, `artifact_compat`), and immutable `simple-downloads-v1.sdn` + `simple-downloads-index-v1.sdn` entries with read-back SHA-256 verification.

### 6.2 Audited Gaps in `.github/workflows/sdk-release.yml` (Baseline `release/1.0.0`)

| # | Gap | Exact Location / Evidence | Required Fix |
|---|---|---|---|
| G1 | `darwin-arm64` excluded from `compiler-smoke` pre-flight | `sdk-release.yml:321-330, 391-395` (`# macOS is not covered`) | Add `"darwin-arm64": "macos-15"` to `SMOKE_JSON` runners + `aarch64-apple-darwin` triple + `DEVELOPER_DIR` / `minos=15.0` setup before `scripts/release/compiler-native-smoke.shs`. |
| G2 | No `rc`-channel cold compiler fallback for `darwin-arm64` | `sdk-release.yml:628-645, 920-995` (only `windows-x86_64-msvc` has cold fallback; `rc-1.0.0-rc.89` lacks darwin assets) | Allow `channel=rc` fallback to build Stage 2 `aarch64-apple-darwin` from `target_commit` under the **7.0 GiB `macos-15` RAM cap** (`file -> obj`, `SIMPLE_FILE_WORKER_BATCH=4`, `threads=1..2`, serialized linking `SIMPLE_RELEASE_LINK_JOBS=1`, `SIMPLE_RELEASE_LINK_THREADS=1`), or dispatch via `release_mac_1` local Mac Studio overflow; keep `channel=stable` fail-closed on an admitted non-seed `darwin-arm64` SPK. |
| G3 | `darwin-x86_64` triple bug & runner mismatch | `sdk-release.yml:241, 256-258, 569, 1057` | Fix line 569 `TRIPLE="x86_64-apple-darwin"` (currently wrong `aarch64-apple-darwin`) and run `darwin-x86_64` qualification on `macos-15-intel` (matching `release.yml:104`, keeping `tier=experimental`, `may_fail=true`). |
| G4 | Missing `darwin-arm64` tools RC & uncached `macos-15` builds | `tools-1.0.0-rc.92` lacks `simple-tools-*-darwin-arm64.tar.gz`; `sdk-release.yml:1084` sets `threads=3` on 7.0 GiB VM | Publish `simple-tools-<ver>-darwin-arm64.tar.gz` (+ `.sha256`) from tools RC, reuse `release_1`/`release_2` cache sets + Homebrew LLVM cache, and clamp `macos-15` to `threads=2` + `batch=4` + serialized 1-thread linking (`SIMPLE_LINK_THREADS=1`). |
| G5 | `.pkg` verification gap & Windows-only flag naming | `sdk-release.yml:1945-1975, 2277-2285` | Add `pkgutil --expand-full` + installed binary smoke (`simple --version`, `spm --version`, Mach-O `arm64`, `minos <= 15.0`) on `macos-15`; introduce `skip_unsigned_installers_on_stable` (keeping `skip_unsigned_msi_on_stable` alias) and share Section 3's Apple Developer ID signing/notarization (`MACOS_TEAM_ID`, `MACOS_INSTALLER_IDENTITY`, `MACOS_NOTARY_PROFILE`, `productsign` + `notarytool` + `stapler` + `spctl --assess`). |
| G6 | No scheduled `release/1.0.0` macOS SDK verification hook | `sdk-release.yml` is `workflow_dispatch`-only defaulting to `linux-x86_64` | Wire scheduled/on-demand `darwin-arm64` dry-run SDK assembly (`publish=false`, `channel=rc`, `variant=release`) into the `release_mac_1` cadence (respecting the Free-plan 5-macOS / 20-global slot budget in Section 2). |

### 6.3 SDK Rollout Order (Integrated with `mac ci build` Cutovers 1–4 & Wave 2–4 Zero-Repeat Bootstrap Plan)

1. **SDK-1 & SDK-2 (IMPLEMENTED in `.github/workflows/sdk-release.yml` + `scripts/release/check-sdk-release-downloads.shs`):**
   - Fixed `darwin-x86_64` qualification runner to `macos-15-intel` while keeping `asm_runner=macos-15` (G3; `TRIPLE=x86_64-apple-darwin` preserved).
   - Added `darwin-arm64` on `macos-15` to `compiler-smoke` with Homebrew LLVM cache, `policy-deployment-target` (`15.0`), and `channel=rc` deferral to bounded cold fallback (G1).
   - Added `channel=rc` cold compiler fallback for `darwin-arm64` under `macos-15` 7.0 GiB RAM caps (`4.5 GiB` budget / `5.0 GiB` cap / `batch=4` / `jobs=1` / `SIMPLE_RELEASE_LINK_{JOBS,THREADS}=1`) while keeping `channel=stable` strictly fail-closed (G2).
   - Fixed `MACOSX_DEPLOYMENT_TARGET` in `assemble` and `qualify` to read `15.0` from protected policy (never `xcrun --show-sdk-version`), clamped `macos-15` fallback builds to `threads=2`, `batch=4`, `5.0 GiB` budget, and added Homebrew download caches (G4).
   - Added `pkgutil --expand-full` + `lipo -verify_arch` + `otool -l` `minos <= 15.0` + native `--version` smoke in `macos-installers`, extended `check-sdk-release-downloads.shs` to cover `macos-installers`, and added `skip_unsigned_installers_on_stable` keeping `skip_unsigned_msi_on_stable` as alias (G5).
   - Added weekly off-peak Sunday 19:17 UTC `schedule` dry-run (`release/1.0.0`, `darwin-arm64`, `channel=rc`, `publish=false`) that skips cleanly until a non-seed `darwin-arm64` compiler RC is published (G6).
2. **Zero-Repeat Bootstrap Integration (aligned with `doc/08_tracking/handover/macos_release_1_0_0_wave2_to_wave4_handover_2027-01-01.md`):**
   - **Never repeat Phase 1 (Rust seed) or Phase 2 (Stage 2 compiler):** Reuse the fresh leak-free Stage 2 binary + `15.0`-verified runtime capsule already built on the local Apple Silicon Mac Studio (`$Q/out10`).
   - **Single Stage 4 -> Phase 7 Slim Chain:** Finish Phase 4 (`core-host-slim`, P4a `simple-debug`+XRay, P4b `simple`, 9 Stage-5 tools) -> link Phase 7 ONCE -> feed Wave 3 verification (`native_backend_spec`, WM Metal perf, `#342`, Aqua/WindowServer `#1337`, Vulkan font guards, `#1330` slim half), Wave 4 V1–V5 + 4-cell perf matrix + `resolve-rc` probes, downloadable `rc-1.0.2-rc.1` (and tools RC), AND downloadable `sdk-1.0.2-rc.1`.
   - **Single Stage 4 Full-CLI (`--composition default`)**: Run ONCE for `#1330` + companion `full_cli_static_fast_path_link_closure_2026-09-03.sdn`.
   - **Single Quiet-Host Wave 2 Stage 3 Resume (`--resume-stage3-from-admitted --jobs=1`)**: Run ONCE from admitted `$Q/out10` Stage 2 to simultaneously close all 5 Wave 2 Stage-3/SCV bugs (`stage3_macos_full_graph_hir_sigsegv_2026_09_21`, `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13`, `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05`, `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06`, `todo320_qualify_macos_jobs_8_below_1000000000_2026-12-31`), provide local `MACOS_GPU_STAGE3_OUTPUT_ROOT` for `#325`/Vulkan live native builds, and package the downloadable Phase 3 (`p3`) SPK.
3. **SDK-3 (Live `release_mac_1` SDK dry-run & promotion):** After publishing `rc-1.0.2-rc.1` and `darwin-arm64` tools RC, run live `sdk-release.yml` dry-run (`platforms=darwin-arm64`, `channel=rc`, `publish=false`) on `release/1.0.0` verifying all 6 `downloads_contract_v1.sdn` gates + `.pkg` smoke + `validate-downloads-manifest.shs`; promote signed/notarized `darwin-arm64` `.spk` + `.pkg` once Section 5 Gate 4 Apple Developer ID secrets are provisioned.
