# Stage 2 matrix `compiler_cli_build`: file-worker pool owner exits 1 silently, 978 modules BLOCKED (2026-12-06)

**Status:** fix-implemented-verification-pending (P1). Blocks the R10 self-hosted bootstrap deploy (todo 879
triage outcome; no deploy happened). Reproducer (`test/01_unit/compiler/driver/file_worker_hir_error_visible_exit_repro_spec.spl`) and prevention (`test/01_unit/compiler/driver/unit_tldr_overlay_owner_metadata_spec.spl`) unit specs pass; pending Stage 2 `compiler_cli_build` matrix verification pass.

## Symptom

The R10 Stage 2 compiler-test matrix row `compiler_cli_build` (full-CLI
`native-build` with the admitted Stage 2 compiler, `--backend=llvm
--low-memory --mode dynload --entry-closure --threads 2`) fails after ~12 h:

```
[file-worker] owner=0/1@0 unit exit=1 hir_claimed=64 mir_claimed=0 closure_incomplete=false orphan_picks=0
[file-worker] owner=0/1@0 status=BLOCKED exit=1 claimed=3304 sealed=0 finished=false
[file-worker] measured worker peak commit=704488 kB (static estimate 31457280 kB, previous run 549756 kB)
[file-worker] inventory incomplete rows=978 policy_fail_fast=false
[file-worker] completed_workers=0 failed_workers=3 failed_modules=978 unfinished=978 peak_live_workers=1/1
error: MIR shard aggregate failure (file-worker pool exit=1 failed_modules=978 claims=3304
  blocked=incomplete worker or ledger publication: owner=0/1@1 exit=1 claimed=0 sealed=0 finished=false);
  link and artifact publication blocked
```

The failing worker unit exits 1 **with no error text at all**: no `[ERROR]`
line, no per-module diagnostic, no panic. It claims its first 64-module HIR
shard (`[hir-shard] done shard=0/1 lowered=64 claimed=64 levels=12`), stores
succeed (`[hir-cache] ... stores=64 refused=0 io_failed=0`), then the pool
owner exits 1 having sealed nothing (`claimed=3304 sealed=0 finished=false`).
978 inventory rows are then reported BLOCKED (pure cascade, not real
failures). The same signature occurs in at least two internal passes of the
row (the row re-runs full unit passes; see
`compiler_cli_build_row_repeated_full_unit_passes_2026-11-28`).

## Evidence

- Candidate: `build/r10-out-2/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`,
  sha256 `b8004a63c5b2a4b3ab2085265abba8b89c3246e73372e55f0576e757ebdb19dc`,
  built from pinned source `a58f16192e14` (= release `d9c2d48b1fb` + #14367).
- Row log (92 MB):
  `build/r10-out-2/stage2-compiler-tests/aarch64-unknown-linux-gnu/verification/logs/compiler_cli_build.log`
  (worktree `/home/yoon/dev/simple-r10-boot`); first-error at line 624252,
  earlier identical pass failure at line 613132.
- Rejection: `.../stage2-compiler-tests/aarch64-unknown-linux-gnu/rejection.env`
  (`reason=stage2-compiler-tests-failed`, `verification_status=89`); summary
  rows: `compiler_version=PASS`, `test_runner_build=PASS`,
  `compiler_cli_build=FAIL`.
- Two independent s2 attempts (2026-12-06 08:48 and 23:38) rejected with the
  same status=89 after long runs, so the failure is deterministic at this pin,
  not transient.

## Ruled out

- **Per-module source errors.** The harness's post-failure diagnostic re-runs
  (`module-diagnostics/attempt.ox5wb2/1..8`) compile the same modules
  serially to relocatable objects: PASS (e.g. `src/app/any_audit/scan.spl`
  2 s, `src/app/arm64_auth_contract/main.spl` 95 s).
- **HIR cache publication I/O refusal**
  (`hir_shard_cache_publication_io_refusal_2026-12-04`): zero `[ERROR]` lines
  in the 92 MB log, `io_failed=0` in every `[hir-cache]` summary.
- **Memory.** Worker peak commit 704 MB against a 30 GB static estimate; the
  process-tree RSS watchdog (cap 57.6 GB) never fired; host had 45–110 GB
  available throughout.
- **`hir_shard_claim_failure_blocks_ledger_2026-10-27` / Windows P3 shard
  aggregate (`p3_mir_shard_aggregate_fail_no_diag_2026-11-15`)**: different
  hosts/phases, but the "aggregate failure with no per-shard diagnostic"
  shape recurs; whatever swallows the worker's error text may be shared.

## Notes for the fix lane

- The worker's real error is being lost: a pool worker exits 1 and neither
  its stderr nor a ledger row records why. First fix the diagnostic gap
  (same ask as `p3_mir_shard_aggregate_fail_no_diag_2026-11-15`), then the
  root cause should name itself.
- Ledger preserved at
  `.../cache/compiler-tools/stage2/b8004a63.../0ad83315.../full-cli/hir/mir-queue-3189247-0`.
- Repro (≈12 h to the failure; the internal pass that fails starts in the
  last hour): `sh scripts/bootstrap/admit-built-stage2-compiler-tests.shs
  --source-root=<pinned-a58f16192e14> --output=build/r10-out-2
  --platform=aarch64-unknown-linux-gnu --backend=llvm --strategy=normal`
  with the s2 env from the R10 driver (72000/108000 s budgets, RSS cap
  57671680 KiB, 2 threads). Driver + logs (`r10-driver.sh`, `driver.log`,
  `s1.log`, `s2.log`, RSS logs, `attempt1/`, `attempt3/`): the scratchpad
  they were in is deleted; the copy on the same host is
  `~/.claude/handover/archive-sessions/6f7ca935/r10.tar.zst`. The output
  directory `/home/yoon/dev/simple-r10-boot/build/r10-out-2/` no longer
  exists there (checked 2026-12-23).
- Host: aarch64 Linux (GB10), 128 GB RAM, host shared with other agent
  sessions (bootstrap concurrency gate active).

## Windows x86_64 corroboration (2026-12-06)

Reproduced independently on Windows x86_64 during Wave 4C Phase 4b full-CLI
build (`pinned-7e2dde642ecd`, admitted Stage 2 producer
`aab04ba74beff82e280e93be6136301d7f1f46e6559852b60e51bee2dab750e0`, entry
`src/app/cli/main.spl`, `core_host_slim`, 1,671 selected modules, `--jobs=2`):

- Both `file-worker` units finished their first 64-module compile batches cleanly
  (`[mir-shard] done owner=0/2@0+fork-m0 claimed=64 passed=64` at `1150.4 s`,
  `[mir-shard] done owner=1/2@0+fork-m0 claimed=64 passed=64` at `2657.9 s`,
  writing `121` `.o` files to `cli-release/cache`), then exited with `unit exit=-1`
  -> `status=BLOCKED exit=1 claimed=64 sealed=0 finished=false`; replacement
  workers `0/2@1` and `1/2@1` exited `status=CRASH exit=-1 claimed=0`, leaving
  `1,543` modules `BLOCKED` and blocking link.
- Measured worker peak commit on Windows was `14,823,032 kB` (14.8 GB per worker).
- Opting out via whole-program (`SIMPLE_FILE_WORKERS=0 SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`)
  reached `batch-81` (`648/1671` modules, `700` `.o` files cached) before single-process
  RSS reached `64,077 MiB` (`resident_kib=65610344`, `headroom_kib=2763260`) and
  terminated with `0xC0000005` (`EXIT=139`) at `batch-82`.
