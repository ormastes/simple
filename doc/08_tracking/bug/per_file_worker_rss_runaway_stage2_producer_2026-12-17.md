# Per-file unit worker RSS runaway on the seed-built Stage 2 producer (OOM at 16G and 24G)

- **Date:** 2026-12-17
- **Severity:** P1. The release cross-compile (`linux-x86_64`, `core-host-slim`)
  cannot finish on any memory cap tried, and the per-file route is the default.
- **Status:** fix-implemented-verification-pending. The root cause is already fixed on
  `release/1.0.0` by `eec57c04044` ("fix(driver): advice barrier scan advances
  its lexer in place", PR #17952), which landed after the producer's source
  `72cc63d84b76`. A Stage 2 producer has not been rebuilt from a source that
  includes the fix, so the fix has not been checked on this lane. Finding 2
  below (the tree budget is checked only when a worker starts) is open.
- **Area:** `src/compiler/80.driver/driver_source_parse_streaming.spl` (unit
  child prologue), `src/compiler/80.driver/driver_advice_scan_v1.spl`,
  `src/app/cli/native_build_main.spl` (`run_ledger_shards`).
- **Related:** `stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16`
  (same mechanism, in the parser and in `stage2-compiler-tests`);
  `native_build_per_file_lane_coordinator_and_worker_rss_2026-11-24.md`
  (the 13 GB worker figure); `compiler_cli_native_build_worker_spab_decode_rss_2026-12-17`
  (a different per-module retention in the same lane).

## Symptom

Producer: the seed-built Stage 2 compiler
`/var/tmp/simple-seedboot-out/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple`
(sha256 `64b17521863db35f...`). It was built from `release/1.0.0` at
`72cc63d84b76` with `bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2
--defer-stage2-compiler-tests --mode=dynload --backend=llvm`. Command:
`scripts/release/cross-compile-platform-rc.shs --platform linux-x86_64 --variant
release --skip-dynlibs --threads 1 --stream-log --verify`. With `--threads 1` the
script sets `SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY=1`. The build loads 2362
files and the closure has 1753 modules.

The build ran in a systemd scope with `MemoryMax` set and swap off. The kernel
killed it three times:

| run | `SIMPLE_FILE_WORKER_BATCH` | MemoryMax | launch -> OOM kill | worker at kill |
|---|---|---|---|---|
| a1 | unset (picked=64) | 16G | 07:56:08 -> 07:58:44 (2.6 min) | 15.6 GB |
| a2 | 4 | 16G | 07:58:47 -> 08:01:43 (2.9 min) | 15.7 GB |
| a3 | 8 | 24G | 09:19:20 -> 09:21:45 (2.4 min) | 24.1 GB |

Process table at the a3 kill: the coordinator held about 0.86 GB RSS, the
`--file-worker` wrapper about 135 MB, and ONE unit child 24.1 GB. In all three
runs the last log line is `[file-worker] unit picked=<N>`. The pool logged
`[file-worker] tree budget: 5234092 kB for workers beside a 1057364 kB
coordinator` (a1). The pool also logged `unit-dispatch total=1753 pure=0
macro=6 aop=31 tldr=1716`, which means the TLDR cache was cold.

The kill came no later at 24G than at 16G, and batch sizes 4, 8 and 64 all
died the same way. So the growth does not depend on the unit's size. It comes
from something the unit child does for the whole closure, at about 8 GB/min
or more.

Evidence (read-only): `C:/dev/simple-linux-crt-wsl-20261212/s2prod-console.a{1-oom64,2-oom4,3-oom24g}.log`,
and `/var/tmp/simple-s2prod-out.a*/logs/simple-bin.log` in WSL distro
`simple-crt-check-20261212`. These directories hold no other files, and the
kernel ring buffer was lost when WSL restarted at 09:30.

## Finding 1: when the growth happens, and the cause

**When.** The unit child prints `[file-worker] unit picked=N` at
`driver_source_parse_streaming.spl:258` (same line at `72cc63d84b76`). The next
output this path would produce is either a `[tldr-fallback] ...` line from
`_unit_tldr_plan_core_v1` (`driver_unit_tldr_imports_v1.spl:444`) or from the
summary scanner (`cache/tldr_summary_v1.spl:79`), or the `[unit-tldr] ...` line
at `driver_source_parse_streaming.spl:378`. None of these appears in any of the
three logs. Two checks show the missing lines are real:

- `print` and `eprint` flush after every line (`src/runtime/runtime.c:1144-1153`).
- The script sends stderr to the same log (`cross-compile-platform-rc.shs:1108`, `2>&1`).
  The unit child's `[scv] decode progress` lines, which go to stderr, do appear.

So the process grew between lines 259 and 378. In that window, on a cold cache,
the only step that touches every source is the seed loop at line 336:
`worker_source_may_declare_advice_v1(source)` runs for every one of the 2362
loaded sources.

**Cause.** At `72cc63d84b76`, `advice_scan_barriers_v1` drives the parser's
streaming lexer through the by-value tuple handoff
`val (updated, kind) = core_lexer_next_token(lexer)`
(`driver_advice_scan_v1.spl:60` at the producer revision;
`core_lexer_next_token` is `10.frontend/core/lexer_struct.spl:2329`). Each
call copies every `CoreLexer` array field, including `source_chars`, once per
token. The copies are never freed. Any source that contains `pc{` passes the
cheap text filter and is lexed in full. The cost per file is quadratic:
`enum_module_body.spl` alone is 165,712 chars. This is the mechanism recorded
in `stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16`.
`eec57c04044` reproduced it on a different Stage 2: per-file unit workers grew
"~4 GB/s right after `unit picked`". gdb showed this stack:
`rt_array_copy <- core_lexer_next_token <- _advice_scan_barriers_tokens_v1 <-
worker_source_may_declare_advice_v1 <- parse_all_streaming_surfaces_in_place_impl`.
That matches this lane's symptom: growth starts right after `unit picked`, is
the same for every batch size, and reaches any cap within minutes.

**Fix (already landed).** `eec57c04044` (on `release/1.0.0`, PR #17952) makes
the scan advance a named local in place with `lexer.next_token_kind()`.
Measured there, one file, seed JIT under a 6 GB cap: `unit_action_key_v1`
(65,844 chars) went from OOM to 0.31 s / 0.09 GB, and `enum_module_body`
went from OOM to 0.33 s / 0.09 GB. The seed test
`lexer_in_place_advance_copy_count` covers the scan-loop shape. Producer
`72cc63d84b76` does not contain this commit:
`git merge-base --is-ancestor eec57c04044 72cc63d84b76` is false.

**Why the 2026-11-24 figure (13 GB max) did not show this.** That measurement
used a self-hosted compiler. The per-token copy comes from how the seed
lowers value-struct stores, so a seed-built Stage 2 is exposed in a way that
build was not. The advice scan has run through the streaming lexer since
`44e1cadfe80` (2026-11-06). In the window since 2026-11-24, no commit to the
TLDR or streaming-parse files in this route changes it.
`git diff 72cc63d84b76 origin/release/1.0.0` is empty for
`driver_source_parse_streaming.spl`, `driver_unit_tldr_imports_v1.spl`,
`cache/tldr_summary_v1.spl`, `cache/module_tldr_sections_v1.spl`,
`driver_tldr_import_route_v1.spl` and `driver_worker_surface_closure_v1.spl`.

**Other callers of the same pattern.** These still call
`core_lexer_next_token` by value: `35.semantics/perf_facts/collection_contracts.spl:208`
(it lexes one declaration snippet, so its cost is quadratic only in the
declaration's length), `10.frontend/treesitter/outline_lexer.spl:368,509`,
`90.tools/formatter/main.spl:62`, `app/io/_CliCommands/run_commands.spl:453`
and `app/optimize/sprof_collection_profile.spl:65`. None of them is in the
per-file unit prologue. They are left alone here. The parser-side tracking is
in the related lexer bug.

## Finding 2: the tree budget is checked only when a worker starts (open)

The `[file-worker] tree budget: ...` line suggests a per-worker limit. Nothing
enforces it on a running worker:

- `run_ledger_shards` (`native_build_main.spl:1649` at `72cc63d84b76`) uses
  `tree_worker_budget_kib` only to price workers and to decide whether a new
  one may start (`shard_pool_spawn_admit_v1`, line 1920).
- `native_build_live_children_peak_kib_v1` (line 1486) sums the RSS of the
  worker's whole subtree. That sum only feeds the price estimate and the peak
  record.
- The pool kills a worker in only two cases: a deadline (`code == -2`, line
  2110) and fail-fast cleanup (line 2228).
- The unit child is started by `NativeFileUnitProcessInvokerV1.run_unit`
  (line 5427). It waits with `shard_child_wait_bounded_v1` (line 5444), which
  is bounded by time only.
- The "RSS guard authoritative" wording in the `[hir-shard]` log refers to an
  external watchdog, `SIMPLE_PROCESS_TREE_RSS_CAP_KIB`, run by the bootstrap's
  managed session. `cross-compile-platform-rc.shs` does not set it.

So, on this route, a unit child that runs away is stopped only by the
cgroup/kernel OOM killer. That kill leaves no `[file-worker] owner=... status=`
line, no ICE breadcrumb and no module name. That is why all three runs end
silently at `unit picked`.

Not fixed here, on purpose. A hard kill at the 5-6 GB tree budget would break
units that are legitimately large: the repo's own 2026-11-24 numbers are a
6.7 GB median and 13 GB max (`doc/07_guide/tooling/bootstrap_options.md`,
"Measured per-file worker prices"). A safer design: watch the worker subtree
and fail with a named diagnostic only near an *enforced* cap (cgroup
`memory.max` or an explicit `SIMPLE_PROCESS_TREE_RSS_CAP_KIB`), not near the
default 6 GiB budget. That needs an owner decision on the threshold. It also
needs a test that can run in a 16-24G scope, and none was available in this
session.

## Verification (pending)

1. Rebuild a Stage 2 producer from a `release/1.0.0` source that contains
   `eec57c04044`. Check with
   `git merge-base --is-ancestor eec57c04044 <producer source>`.
2. Re-run the a3 command (MemoryMax=24G, batch 8, or batch unset). Expected:
   a `[unit-tldr] unit=... parsed=...` line follows `[file-worker] unit picked=`,
   and the unit child stays far below the cap during the prologue. On a cold
   cache, the RSS sample taken at that line should be in single-digit GB.
3. If the child still grows before `[unit-tldr]`, the next suspect is the
   cold-cache summary walk of the whole transitive closure in
   `_unit_tldr_plan_core_v1` (`driver_unit_tldr_imports_v1.spl:332-453`). Its
   text garbage is never reclaimed, but it is linear in source bytes, so on
   its own it should cost about 1 GB.

No build was run in this session. A long owner-approved build was running in
the only Linux distro, and only one heavy process is allowed at a time.


## 2026-12-30 Lane A2 Telemetry (`spark-f0ce`, `linux_aarch64`, Stage-2 `6092edd06d1c`)

- 2026-12-30 vp-a2 (linux_aarch64 spark-f0ce, Stage-2 source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97 sha256=d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81): HELD verification_pending. Single worker (5 units picked, batch=64, MemoryMax=63500M) peaked 42639388 KiB (40.66 GiB, 2.54x over 16777216 KiB cap) during LLVM IR translation of compiler.frontend.generated.ast_semantic_value (tree peak 43873336 KiB / 41.84 GiB, cgroup memory.peak=45086232576 B / 41.99 GiB, 0 RSS-CAP events). Stopped cleanly at 3946s (242/4701 .o). Blocker blk_vpl4_producer_worker_rss retained. Evidence: doc/08_tracking/bug/evidence/rel100_vp_a2_stage2_cli_rss_2026-12-30.md
