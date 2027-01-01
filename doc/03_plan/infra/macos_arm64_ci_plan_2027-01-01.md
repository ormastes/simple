# Simple CI on Apple Silicon (`aarch64-apple-darwin`)

Date: 2027-01-01 (KST)
Target Branch: `release/1.0.0`
Protected Policy Config: `config/ci/macos_arm64_ci.sdn`
Shared Entry Point: `scripts/ci/macos-arm64-ci.shs`
Workflows: `.github/workflows/macos-arm64-ci.yml`, `.github/workflows/macos-arm64-p4-ci.yml`, `.github/workflows/platform-wide-rc.yml`, `.github/workflows/rr-remote-build.yml`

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

1. Live GitHub Actions `macos-15` execution of `.github/workflows/macos-arm64-ci.yml` (measuring live 10-minute PR budget & cold/warm cache restore times).
2. Live hosted `macos-15` vs local Mac Studio `compare-receipts` check on the same protected commit SHA & warm input set.
3. Live SCI/KMS `sci-sign-v1` endpoint and Apple Developer ID signing/notarization secrets provisioning before enabling automatic release promotion.
