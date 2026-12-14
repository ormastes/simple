# Release 1.0.0 Bootstrap & Benchmark Handover — Remaining Work (`R0`–`R7`)

**Status:** BLOCKED (Windows host ownership, frozen evidence bundle, and Windows GNU/LLVM-23.1.7 toolchain absent on `aarch64` Linux)
**Date:** 2026-12-10 (KST)
**Branch:** `release/1.0.0` (verified at `484ab40fd88`, `0` commits behind `origin/main` / `763` commits ahead)
**Plan:** [release_1_0_0_bootstrap_benchmark_handover_2026-12-10.md](../../03_plan/infra/bootstrap/release_1_0_0_bootstrap_benchmark_handover_2026-12-10.md)

---

## Current-Host Scope Completed (`thor`, Linux `aarch64`)

Executed on `Linux thor 6.8.12-1021-tegra aarch64` (122 GiB RAM, 0 B swap, `go1.22.2 linux/arm64`, `clang-18` + `llvm-ar` in `~/.local/simpleos-tools/bin/`):

1. **GitHub & branch sync:** Fast-forwarded local `release/1.0.0` to `origin/release/1.0.0` (`484ab40fd88`, +47 commits past handover tip `f50d82da27959748e66221c4288e6fb225e1e53b`). Verified `origin/main...origin/release/1.0.0` = `0 / 763`. Verified handover GitHub Actions status without dispatching duplicates: `47919280940` (`completed/failure`), `47900318993` (`queued`, `jobs: []`).
2. **Local gates & preflight:**
   - `sh scripts/check/fast-verify-bootstrap-scripts.shs`: `PASS — 9 protected bootstrap script(s) verified (full)` (resolved on `release/1.0.0` after PR `#15889`).
   - `sh scripts/resource/run-with-job-memcap.shs --selftest`: `PASS` (non-Windows fallback).
   - `sh scripts/check/check-bootstrap-stage2-sanity-environment.shs`: `PASS` (4 production-boundary cases, 11 rejected reserve cases).
   - `sh scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS`.
   - `find doc/06_spec -name '*_spec.spl' | wc -l`: `0`.
   - `sh scripts/check/check-bootstrap-preflight.shs` (with Cargo + LLVM tools on `PATH`): `cargo` (`cargo check --profile release --bin simple`), `disk` (665 GiB >= 20), and `markers` ok; `seed-banner blocker-probe` failed because `bin/simple` (`simple-bootstrap 1.0.0-rc.1`, `bin/release/aarch64-unknown-linux-gnu/simple-runtime` built Dec 2) is a Stage-3 bootstrap binary (`error: unknown command 'run'`).
   - `bin/local/simple` (Rust seed `Simple Language v1.0.0-rc.1`, `build-commit: f900ca27a82fe7ca37cef599929993d332a80319`) executed Hello World (`hello-thor-check`, exit 0).
   - `bin/simple native-build --entry examples/01_getting_started/hello_native.spl --entry-closure --runtime-bundle auto` under `run-with-job-memcap.shs --max-mem-mib 12288`: looped in pre-PR-#15302/#15647/#15905/#15908 `[scv] decode progress=.../51528` (>90 s) and was stopped cleanly with temp cache removed.
   - `sh scripts/check/check-sdn-crc32-sealed.shs --rev HEAD` detected stale `xxh3` seal on `doc/08_tracking/todo/todo_db.sdn` (`want b3b6cc0ce9c23288 got 615d0cdae48111e8`) from `#15913`; resealed alongside adding `TODO 1136` and `TODO 1137`.

---

## TODO 1136 — Windows `release/1.0.0` Alias-Corrected Phase 2/3/Full-CLI Qualification (`R0`–`R5`, `bootstrap`, `P1`)

# TODO: (r100-bootstrap-p2-p5) Reserve Windows host with frozen evidence bundle and complete R0-R5 qualification for release_1_0_0_bootstrap_benchmark_handover_2026-12-10

### Missing Prerequisites & Blocked Artifacts
- **Owner:** Windows bootstrap operator (requires reserved Windows host with sustained RAM/commit headroom and no competing `seed.exe` allocations).
- **Host / Toolchain:** Windows `x86_64`, GNU Windows ABI, `LLVM 23.1.7`, `host-resource-monitor.ps1` / Win32 Job Object cap (`scripts/resource/run-windows-job-memcap.py` / `scripts/resource/run-with-job-memcap.shs`), `SIMPLE_FILE_WORKERS=1`, `SIMPLE_FILE_WORKER_BATCH=4`, `PHASE_LADDER_SELFHOST_THREADS=2`, 8 GiB reserve, 12 GiB cache limit, 24 GiB watchdog ceiling.
- **Host-local evidence & unpushed commits absent from `thor` and git:**
  - `C:/dev/simple-bootstrap-evidence-20261207/campaign.sdn`
  - `C:/dev/simple-release-r100-storage-20261208` at unpushed commit `d9cfef023307da09fc90628b2b69fe8c00a7822d`
  - Phase 1 predecessor `build/ladder/in/windows-x86_64-p1/simple.exe` / `build/bootstrap/stage1/simple.exe` (SHA-256 `63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234`)
  - Reusable private caches `build/ladder/cache/phase2/default/` and `build/ladder/cache/runtime-objects-v1/`
  - Recovery scripts `sibling-p2-20261208/build-alias-batch4.sh`, `build-alias-isolated.sh`, `host-resource-monitor.ps1`
  - Archived sibling P2 `sibling-p2-qualified-20261209/` (source `8c263e3bf45246f6cdd74bcd4d5a628aa6a9137a`, SHA-256 `4aaa860e5d59895f1acd0427bb22c7f981d1e237aee6f35f085112788c3ffea9`)

### Exact Resume Steps (`R0`–`R5`)
1. Confirm Windows host reservation (`R0`), verify digests of frozen source `d9cfef02...`, P1 predecessor `63bce82f...`, and caches; compare read-only against `origin/release/1.0.0` (noting `#15647` / `f394db55...` merged post-`d9cfef02`).
2. Start independent monitor `powershell -NoProfile -File .\host-resource-monitor.ps1 -OutputCsv .\<attempt>-host.csv -DurationSeconds 43200 -IntervalSeconds 10 -RootPid <owned-build-root-pid>` and run `R1` (`build-alias-batch4.sh` / `build-alias-isolated.sh` with fresh attempt ID/output/receipt).
3. Verify `R2` (1,689-module inventory, real new P2 Hello `phase-ladder-2-ok` exit 0), `R3` (7-module ordinary/file-worker + SCV generation/changed-source parity), `R4` (P3 producer in private worktree/cache), and `R5` (full CLI, `simple_test_runner`, `simple_build_runner`, `simple_mcp_server`, `simple_lsp_mcp_server`, native SPipe + `AGENTS.md` Step 4 checks).

---

## TODO 1137 — Quiet-Host Matched Benchmark vs Go & Final Candidate Admission (`R6`–`R7`, `release`, `P1`)

# TODO: (r100-bootstrap-benchmark-r6-r7) Run quiet-host matched cold/warm/edited + fresh-app warm-library benchmark vs Go 1.27.4 and complete R7 admission

### Missing Prerequisites & Blocked Artifacts
- **Owner:** Windows bootstrap & performance qualification operator (depends on `TODO 1136` `R2`/`R3`–`R5`).
- **Host / Artifacts:** Quiet Windows host window, qualified `R2` candidate executable + independent `R2` SHA-256 receipt, Go `1.27.4`, and host-local `perf-resume-driver-20261209/measure.py` + prior baseline `perf-resume-sibling-go-20261209/results/{measure.sdn,host-load-correction.sdn}`.
- **Unmet Targets at Handover:** Unchanged warm `< 500 ms` (stretch `< 200 ms`; archived sibling was `347.6 ms` loaded vs Go `413.6 ms`), cold (`27.103 s` vs Go `15.728 s`), edited (`964.4 ms` vs Go `435.6 ms`), and fresh-app warm-library reuse parity.

### Exact Resume Command (`R6`–`R7`)
```sh
python perf-resume-driver-20261209/measure.py \
  --candidate <archived-qualified-exe> \
  --candidate-sha <R2-expected-sha256> \
  --source-sha <exact-source> \
  --host-load idle_after_phase2 \
  --output <new-results-directory>
```
Then complete `R7` review and protected candidate admission against `release/1.0.0` (observing queued run `47900318993` without duplicate dispatch).

---

## 2026-12-11 re-check (Linux x86-64 workstation, subsystem-3 session)

State re-verified from a non-Windows host; no unblock available here:
- Frozen alias-corrected source `d9cfef023307da09fc90628b2b69fe8c00a7822d` is still **not pushed** (absent from this clone and from origin reachable refs).
- GitHub Actions: `47919280940` still `completed/failure` (phase2 checkpoint branch); `47900318993` still `queued` (release/1.0.0 Phase Ladder) — unchanged since handover.
- TODO 1136/1137 remain `open` in `todo_db.sdn`.

Conclusion: R0–R7 still require the reserved Windows x86_64 host with the host-local evidence bundle, P1 predecessor, private caches, recovery scripts, LLVM 23.1.7 GNU toolchain (R0–R5) and the quiet-host window + Go 1.27.4 baseline + perf driver (R6–R7). Nothing on this Linux host advances either TODO; no duplicate CI dispatched.
