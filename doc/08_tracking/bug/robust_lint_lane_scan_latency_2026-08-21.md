# Robust lint lane scan exceeds bounded verification time

Status: VERIFICATION_PENDING (2026-12-24, vpclean-l2). Missing: a Stage 4 run over the directory and a directory latency gate; see blk_vpl2_lint_dir_stage4_latency. Earlier: VERIFICATION_PENDING (2026-12-19; w2b-reconcile) — Removed non-HW blocked state; implementation exists and awaits Stage-4/cross-host verification matching linked verification_pending TODO.

After repairing split profile parsing and lint admission, running robust lint
over `src/lib/nogc_async_mut` produced no terminal verdict or filtered SFFI
diagnostic within 120 seconds and was stopped. Per-file robust checks terminate,
so the defect is in directory-scale discovery/execution rather than SFFI009 or
SFFI010 semantics.

The migration workaround is the source-only SFFI call-authority census. It
scans the complete owned source/test tree in 24.21 seconds with 7,424 KiB peak
RSS and supports a fail-on-missing gate. It is deliberately not called from a
runtime hot path.

Required fix: profile directory lint with phase timings, reuse parsed/compiler
state across files, avoid repeated module loading, and add a realistic warm
latency/RSS release gate. Do not weaken or skip AST lints to meet the target.


---

## Lane disposition 2026-11-13 (p3-misc-b)

open scan-latency item per in-file status (no terminal verdict produced); owner: robust-lint lane.
---

## Lane disposition 2026-11-13 (live-p3-l4, work/live-p3-l4-20261113, base f790f7f266e)

Concurs with p3-misc-b: the recorded required fix (phase timings, cross-file compiler-state reuse, avoiding repeated module loading, warm latency/RSS release gate) is a lint-lane performance program, and the migration workaround (source-only SFFI call-authority census, 24.21 s / 7.4 MiB over the whole tree) remains the honest fallback. Profiling directory-scale lint on this Windows interpreter host would produce numbers no one can gate on. No in-lane change. Owner: robust-lint lane.

## Update 2026-11-29

- **Lane:** `lint-doctest` (`work/p3-app-lint-doctest-20261129`) — **LIVE REPRODUCED, KEPT OPEN**.
- **Live checks:**
  - `sh scripts/check/check-lint-cost-budget.shs` -> `PASS — 1 fixture(s) checked, lint completed in 2s of a 240s budget (load=13.05, concurrent simple=14)`.
  - `timeout 45 bin/simple lint --profile=robust src/lib/nogc_async_mut` -> exited `124` (timed out after 45.01s, `user 3m59.389s`, `sys 2m33.469s`, printing `[engine-demotion] reason=lint-jit-parity-unproven detail=src/app/cli/lint_entry.spl` and no terminal verdict). Under the Rust bootstrap seed, `run_lint_command` fans out child processes that each interpret `lint_entry.spl`.
- **Status:** `open` -> `open` (shard `doc/08_tracking/bug/db/robust_lint_lane_scan_latency_2026-08-21.sdn` created and sealed; requires Stage 3/4 pure-Simple compiled binary + cross-file compiler/module-state reuse).

## Update 2026-11-30 — p3-w3 lane (Windows x86_64, base `3c31accdba0`)

**Reproduced on a bounded set and kept OPEN.** No contained hot path was found.

Seed `C:/dev/keep/seeds/simple-local-20261127l.exe`. Lint is demoted to the
interpreter (`[engine-demotion] reason=lint-jit-parity-unproven`). CPU is the
process `TotalProcessorTime` from PowerShell; no child processes were seen in
any run.

| command (`lint --profile=robust ...`) | CPU s | result |
|---|---|---|
| `--jobs 1 amqp_utils.spl` (315 B) | 14.80 | pass |
| `--jobs 1` with 4 small files (315 to 949 B) | 20.17 | pass |
| same 4 files, default jobs | 19.16 | pass, 0 children |
| `--jobs 1 --max-files 4 src/lib/nogc_async_mut` | 60.23 | `only 4 of 2030 file(s) analysed` |

- **Startup is about 13 s.** Each extra file then costs about 1.8 s, so the
  in-process session (`Linter` reused across files) already amortises startup.
- **The directory row is not directory overhead.** Its first 4 sorted files
  total 26 KB, against about 2 KB for the explicit set.
- **Discovery is cheap.** `discover_spl_files` over all 2030 files takes 164 ms,
  and `source_path_identity` for all of them takes 395 ms (in-process probe).
- **The real cost is per-file.** Interpreted lint costs about 1.5 to 10 s CPU
  per file, and the directory has 2030 files. Closing this needs compiled lint
  (an admitted Stage 3/4 binary) or per-rule cost work. `--max-files` /
  `--budget-ms` already give a bounded run with an honest `incomplete` verdict.

Scope of the "no contained hot path" verdict: the **serial in-process path**
only. Fan-out did not trigger on this host (0 children with default jobs), so
the reported 11-29 Linux shape was not exercised here: one child per file, each
re-interpreting `lint_entry.spl`. With ~13 s startup against ~1.8 s per extra
file in-process, per-file children pay startup every time. Next candidate fix:
give each fan-out child a contiguous chunk of files. Child-stats mode already
runs a serial list and prints one aggregate line, but the timeout/no-result
accounting near `src/app/io/cli_lint_commands.spl:621-650` counts one file per
child and would need to change with it. Not attempted in this lane.

---

## VERIFICATION-PENDING (2026-12-05, rb-lintlat)

Found cross-file state recomputed per file: `check_semantic_api_decls_for_package` re-parsed the directory's `__init__.spl` manifest for every linted file (text was memoized, the parse was not). Now `semantic_api_manifest_parse_cached` parses once per distinct manifest text (bounded 256). Specs: unit `semantic_api_manifest_parse_cache_spec`, integration `lint_dir_scan_manifest_reuse_spec`, acceptance `robust_lint_scan_latency_spec`. Not executed: no native binary on this host (deployed bin/simple.exe stale), so before/after time and RSS are NOT measured; dominance of this cost is unproven. Other candidate: fan-out spawns one child process per file (cli_lint_commands.spl ~636), paying startup each time. Remaining work tracked in todo 912.

## Update 2026-12-08 — goal-a3-4 (ARM64 Linux)

- Verified all three manifest-parse-cache specs pass in `--mode=interpreter`:
  - `test/01_unit/compiler/lint/semantic_api_manifest_parse_cache_spec.spl`: `2/2` passed
  - `test/02_integration/compiler/lint/lint_dir_scan_manifest_reuse_spec.spl`: `1/1` passed
  - `test/03_system/compiler/lint/robust_lint_scan_latency_spec.spl`: `1/1` passed
- Directory-scale robust lint scan latency (2,030 files, child fan-out chunking,
  compiled Stage 3/4 lint, and native time/RSS measurements) remains `open`.
