# Profile HIR workers re-parse the whole closure and exceed the 1800 s internal timeout

- Status: fix-implemented-verification-pending — `worker_hir_owner_v1.spl` + `driver_hir_recovery.spl` + `native_build_main.spl` preserve `code=-2` and `TIMEOUT` state on deadline expiry (`8cb0a5aebf4` / `product-frontend-policy.shs` / `admit-built-stage2-compiler-tests.shs` already cut frontend floor and price/scale Linux HIR workers); full 7005-module `compiler_cli_build` row verification pending.
- Severity: P1 (perf). Blocks Stage 2 admission: `stage2-compiler-tests` rows `compiler_cli_build` / `test_runner_build` fail with `HIR aggregate failure`.
- Found: 2026-11-20, ubuntu-p2 (WSL2, 64 GB) phase 2 at `4ea6d974967`
- Component: profile HIR shard workers (`src/app/cli/worker_hir_owner_v1.spl`, `src/app/cli/native_build_main.spl`), bootstrap verify timeout policy
- Related: `hir_worker_deadline_retirement_reason_empty_2026-11-20.md` (PR #10526 named the deadline; this record tracks the cause)

## Observation
`compiler_cli_build`: coordinator loads 7005 files in ~150 s, then launches 3 HIR workers (estimate 9 GB each). Each worker repeats the whole frontend prologue (`phase2:surface` over the full closure) and never claims a module before the row's `native_internal_timeout_seconds=1800` deadline. Row elapsed 1832 s, measured worker peak commit 10,029,610 kB (static estimate 9,000,000 kB). All owners end BLOCKED, `claimed=0`.

## Needed
- Workers must reuse the coordinator's parsed closure / surface (or a published summary) instead of re-parsing ~7005 files each, OR
- the verify timeout for these rows must be fitted to the measured prologue (stopgap only; record the measured cost).
- The 9 GB worker estimate is ~11% under the measured 10 GB commit.
- Reap should report `TIMEOUT`, not `BLOCKED`, when an owner retired on its own deadline.

## Repro
`bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2 --mode=dynload --jobs=12 --no-mcp`, `COMPILER_BUILD_TIMEOUT_SECONDS=900`, `SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB=50331648`. Wall 8636 s, peak 33.5 GB.

## Update (2026-12-07, Batch A1-7)

- Fixed `TIMEOUT` vs `BLOCKED exit=-1` misclassification on HIR deadline retirement:
  - Added `deadline_expired: bool` and pure `worker_hir_reaped_exit_code_v1` in `src/app/cli/worker_hir_owner_v1.spl` so deadline-triggered retirements preserve `code = -2` instead of overwriting it with `-1` when V4 cleanup/signal flags are present.
  - Added `hir_shard_reap_state_with_block_reason_v1` in `src/compiler/80.driver/driver_hir_recovery.spl` and wired `ready_deadlines[idx] = hir_owner.deadline_expired` in `src/app/cli/native_build_main.spl` so deadline-retired pools classify as `TIMEOUT` rather than `BLOCKED`.
- Verified unit specs: `test/01_unit/compiler/driver/hir_shard_timeout_state_spec.spl` (7/7 PASS) and `test/01_unit/app/cli/hir_worker_deadline_exit_code_spec.spl` (4/4 PASS). Confirmed `8cb0a5aebf4` already lowered the frontend pre-HIR floor (3.9 GB -> 1.3 GB) and `scripts/bootstrap/lib/product-frontend-policy.shs` / `admit-built-stage2-compiler-tests.shs` already scale HIR worker estimates/timeouts on Linux.
- Pending verification: full 7005-module `compiler_cli_build` `stage2-compiler-tests` matrix run.
