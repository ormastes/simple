# macOS darwin-arm64 Slim RC Continuation & Bootstrap `/verify` Gate

**Status:** OPEN (P1: RC continuation & Verify All; P2: `bootstrap.shs --verify`)
**Date:** 2026-12-08
**Branch:** `release/1.0.0`

## Completed Prerequisites (Already Landed on `release/1.0.0`)

- Stage4 build/verify fixes and Darwin `miniaudio` `COMMON` lock fix merged on `release/1.0.0`.
- PR `#15343` (`5fef3de4e4f12ec4beb20c02a961e4eb3b83b95a`, Carbon-reviewed `APPROVE`) merged on `release/1.0.0`: P2, P3, and P4 now all default to `core-host-slim` (`src/compositions/core_host_slim` + `src/compositions/backends_host_only`, omitting `src/os` and `src/plugins`).
- Native Rust runtime artifacts in `/Users/ormastes/work/mac_rc/runtime-artifacts-top/` rebuilt from `5fef3de4e4f` (`libsimple_compiler_backfill.a`, `libsimple_native_all.a`, `libsimple_runtime.a`, ad-hoc signed `libsimple_runtime.dylib`) and verified (`check-macos-cocoa-runtime-owner.shs`: `PASS`, `COMMON_COUNT=0`).

---

## TODO 1102 — Automatic Post-Deploy `/verify` Gate in `bootstrap.shs` (`bootstrap`, `P2`)

# TODO: (bootstrap-verify) Add --verify post-deploy production-readiness gate to scripts/bootstrap/bootstrap.shs

### Gap
`scripts/bootstrap/bootstrap.shs` (via `build-phase3-phase4.shs`, `phase4.shs`, and `phase7.shs`) currently verifies binary health (`--version`/smoke), `p4a-sanity`, `check-slim-core-acceptance.shs`, and the `phase7.shs` `SIMPLE_LINKER=internal` Hello gate automatically, **but does not run the full `AGENTS.md` Step 4 `/verify` gate**:

1. `<runtime> check src/compiler`
2. `<runtime> check src/lib`
3. `<runtime> check src/app/mcp`
4. `<runtime> check src/app/simple_lsp_mcp`
5. `SIMPLE_LIB=src <runtime> test test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter`
6. `stage4_*_spec.spl` and `slim_core_closure_ratchet_spec.spl`
7. `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged`
8. Deployed artifact audits (`Mach-O LC_MAIN stacksize = 67108864`, `0` `__LLVM` segments, `--emit-shared` `.dylib` smoke)

### Acceptance Criteria
- Add `--verify` (and optional post-P5/P7 gate wiring) to `scripts/bootstrap/bootstrap.shs` without regressing `config/check/bootstrap_protected_scripts.sdn` seals or fast unit/contract test suites (`check-bootstrap-unified-scripts-contract.shs`, `bootstrap-main-entry-phase-plan-test.shs`, `bootstrap-phase3-7-dispatch-test.shs`).
- Document the flag in `scripts/bootstrap/bootstrap.shs --help`.

---

## TODO 1103 — macOS `darwin-arm64` 11-Binary Slim RC Build, `V1`–`V5` Verify All, 4-Cell Perf Matrix, and GitHub RC Publication (`release`, `P1`)

# TODO: (macos-arm64-slim-rc) Run remaining macOS darwin-arm64 11-binary core-host-slim RC build, V1-V5 Verify All, 4-cell perf matrix benchmark, and GitHub prerelease publication

### Retained Host Workspace & Scripts (`/Users/ormastes/work/mac_rc/`)
- Synced clean repo checkout: `/Users/ormastes/work/mac_rc/repo` (`release/1.0.0`)
- Verified runtime libraries: `/Users/ormastes/work/mac_rc/runtime-artifacts-top/`
- 11-binary slim Stage2->P3->P4->P7 runner: `/Users/ormastes/work/mac_rc/run-step2-synced.shs`
- Atomic local deploy + `LC_MAIN stacksize=67108864` / `__xray` parity check: `/Users/ormastes/work/mac_rc/deploy-local-release-bins.shs`
- Verify All lane scripts:
  - `/Users/ormastes/work/mac_rc/matrix-bench/run-lane-v1-gpu.shs`
  - `/Users/ormastes/work/mac_rc/matrix-bench/run-lane-v2-link-mcp.shs`
  - `/Users/ormastes/work/mac_rc/matrix-bench/run-lane-v3-check-audit.shs`
  - `/Users/ormastes/work/mac_rc/matrix-bench/run-sharded-specs.shs`
- 4-cell perf matrix: `/Users/ormastes/work/mac_rc/matrix-bench/run-4cell-and-perf.shs`
- RC qualification, staging, and publication:
  - `/Users/ormastes/work/mac_rc/qualify-and-stage-rc.shs`
  - `/Users/ormastes/work/mac_rc/stage-extra-rc-assets.shs`
  - `/Users/ormastes/work/mac_rc/publish-and-verify-gh-rc.shs`

### Exact Resume Commands
First pull `release/1.0.0` cleanly inside `/Users/ormastes/work/mac_rc/repo`:

```sh
env -u GITHUB_TOKEN -u GH_TOKEN git -C /Users/ormastes/work/mac_rc/repo pull --ff-only origin release/1.0.0
```

1. **11-Binary Slim Build + Local Deploy (`~2-3h` wall-clock):**
   ```sh
   sh /Users/ormastes/work/mac_rc/run-step2-synced.shs
   sh /Users/ormastes/work/mac_rc/deploy-local-release-bins.shs
   ```

2. **`V1`–`V5` Verify All (against P7/deployed `simple` & `simple_test_runner`):**
   ```sh
   P7_BIN=/Users/ormastes/work/mac_rc/stage-p34-top/p7-internal-linker/bin/simple
   P7_RUNNER=/Users/ormastes/work/mac_rc/stage-p34-top/p7-internal-linker/essentials/simple_test_runner
   sh /Users/ormastes/work/mac_rc/matrix-bench/run-lane-v1-gpu.shs "$P7_BIN" "$P7_RUNNER"
   sh /Users/ormastes/work/mac_rc/matrix-bench/run-lane-v2-link-mcp.shs "$P7_BIN" "$P7_RUNNER"
   sh /Users/ormastes/work/mac_rc/matrix-bench/run-lane-v3-check-audit.shs "$P7_BIN"
   sh /Users/ormastes/work/mac_rc/matrix-bench/run-sharded-specs.shs "$P7_BIN" "$P7_RUNNER"
   ```
   Also confirm `otool -l` shows `0` `__LLVM` segments on deployed binaries, run a `--emit-shared` `.dylib` smoke test, and run `stage4_*_spec.spl` + `slim_core_closure_ratchet_spec.spl`.

3. **4-Cell Perf Matrix Benchmark:**
   ```sh
   sh /Users/ormastes/work/mac_rc/matrix-bench/run-4cell-and-perf.shs "$P7_BIN" "$P7_RUNNER"
   ```

4. **Stage, Publish & CI-Qualify GitHub RC Prerelease (ask user only before pushing release tag/publishing externally if policy requires confirmation):**
   ```sh
   VER=1.0.0-rc.<N>
   sh /Users/ormastes/work/mac_rc/qualify-and-stage-rc.shs "$VER"
   sh /Users/ormastes/work/mac_rc/stage-extra-rc-assets.shs "$VER"
   env -u GITHUB_TOKEN -u GH_TOKEN sh /Users/ormastes/work/mac_rc/publish-and-verify-gh-rc.shs "$VER"
   env -u GITHUB_TOKEN -u GH_TOKEN gh workflow run macos-arm64-p4-ci.yml --repo ormastes/simple --ref release/1.0.0
   ```


## 2026-12-09 Apple M4 Verification (`work/mac-fix-bugs-20261209`)

- **Protected bootstrap permission check:** `sh scripts/check/check-protected-bootstrap-user-permission.shs` -> `PASS — no protected P3/P4 bootstrap scripts modified` (`EXIT=0`). No protected `scripts/bootstrap/**` files were modified.
- **Status confirmation:** `scripts/bootstrap/bootstrap.shs` already implements `--verify`, `--verify-only`, and `--verify-runtime`, and `doc/08_tracking/todo/todo_db.sdn` marks TODO `1102` as `closed`.
- **Recommendation:** Keep TODO `1102` `closed`; `1103` (slim RC distribution) remains governed by the protected release/bootstrap pipeline.
