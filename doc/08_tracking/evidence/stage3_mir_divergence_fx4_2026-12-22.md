# stage-3 MIR divergence — lane fx4 poll + trace-run recipe (2026-12-22)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx2_2026-12-22.md` (fx2)
and the instrumentation landed by lane fx3 (commit `58519dad7fe`,
`SIMPLE_IMPL_SELF_TYPE_TRACE=1`, prints in
`src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl` ~line 396 and
`declaration_lowering.spl` ~line 124).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. What this lane owns

fx3 launched a detached instrumented P2→P3a rebuild from `/d/wb` pinned at
instrumented HEAD `58519dad7fe`:

- driver: nohup bash pid **14656**, log `/d/tmp/fx3/driver.log`
- P2 transcript: `/d/tmp/fx3/p2.log` (`bootstrap-windows.sh --full-bootstrap
  --stop-after-stage2 --defer-stage2-compiler-tests --jobs=half
  --invalidate-cache=stage2`)
- P3a transcript: `/d/tmp/fx3/p3a.log` (`build-phase3-phase4.shs --phase=p3a
  --p2-bin=<stage2-admitted/simple.exe> --win-config=mingw`)
- stage log: `/d/wb/build/phased-selfhost/logs/stage3-a.log`
- env per diagnosis_05/06 (PATH: `/c/msys64/clang64/bin` first, then
  `/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin`;
  `SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64`)

Expected output binary: `/d/wb/build/phased-selfhost/phase3-a/simple.exe`
(overwrites the pre-instrumentation 9361e103… binary; the old P3b-failing
binary must not be used for trace analysis — it has no instrumentation).

## 2. Poll log (lane fx4)

| KST | driver state | P2 | P3a |
|---|---|---|---|
| 15:54 | pid 14656 alive, `start 2026-12-22T15:42:05+09:00 HEAD=58519dad7fe` | building Rust seed compiler + runtime library (started 15:42) | not started |
| 15:57 | alive | `event=step rust-authority-target-key elapsed_s=1`, seed cargo build in progress (`rust-seed-build.log`) | not started |
| 16:08 | alive | cargo seed build done (`cargo-build-or-skip elapsed_s=1174`), junction materialization in progress | not started |
| 16:22 | alive | `phase1-snapshot-preserve` done; entering self-host stages | not started |
| 16:37 | alive | stage-2 native build COMPLETE (`Cache: reused 0; rebuilt 1833`, 0 failed) from the instrumented tree — instrumented source is stage-2-clean; running bootstrap compiler sanity | not started |
| 16:52 | **P2 rc=0 16:51:12** (~69 min); **P3a start 16:51:41** | PASS (sanity gate VERDICT DEFERRED, tests deferred per `--defer-stage2-compiler-tests`; admission not required for explicit `--p2-bin` P3a) | running (`p3a.log` opened) |
| 17:09 | alive (pid 14656) | PASS (final) | healthy: `native_staged done=48 total=1790 failed=0`, MIR `1700/1790`, fresh codegen-pool cache (`se4dd3b3b…`, source change → `cached=0` as expected); all log `failed=` counters 0 |

Producer note (16:52): the driver picked
`p2bin=…/pinned-0c4426e055c0/…/stage2-admitted/simple.exe` — the **original
wb2-admitted stage-2** (sha256 5adc779e…, the exact producer lineage of the
diverging 9361e103… P3a), not the just-rebuilt 58519dad7fe8 stage-2 (whose
admission was deferred, so no `stage2-admitted/simple.exe` exists under the
new pinned tree; the driver's `find … | head -1` therefore matched the old
pinned copy). This is **methodologically acceptable — arguably better**: the
divergence lives in the stage-2 codegen, and the new P3a is now produced by
the *same* stage-2 binary that produced the original failing P3a, while the
instrumentation still lands in P3a because it is compiled from the
instrumented 58519dad7fe source (fx2+fx3 deltas only). The trace prints fire
when P3a executes the frontend, not when stage-2 compiles it. (The 69-min P2
rebuild doubles as evidence that the instrumented source is stage-2-clean.)

Poll method: `grep '[fx3-driver] P3a rc' /d/tmp/fx3/driver.log` +
`grep -c '=== [P3a] PASS' /d/wb/build/phased-selfhost/logs/stage3-a.log`;
driver aliveness via `tasklist //FI "PID eq 14656"` (`ps -p` does not see
Windows PIDs from Git Bash — 15:54 first check false-flagged the driver as
dead for exactly this reason).

Lane budget note: fx3's ETAs were P2 ~16:35 KST and P3a ~21:00 KST; this
lane's budget (~1 h 50 m from ~15:54 KST) expires long before P3a completes.
If that holds, this doc lands with the poll progress above and the
trace-run recipe below; the trace-catch + analysis moves to the next lane,
which continues polling the same driver (pid/log paths unchanged).

## 3. Trace-run recipe (execute the moment '[fx3-driver] P3a rc=0' appears)

Baseline expectation from fx2: the repro **passes** MIR from a non-git dir and
**fails** (2× `no record identity`, `self` typed `TypeParam("Sock")`) from a
git-initialized dir. The trace pair must show, on the failing (git/snapshot)
run, where `Named` becomes `TypeParam`:

- `lowered=`/`final=` in the lower_impl print: if `lowered=TypeParam(...)`
  then `lower_type(impl_.type_)` itself diverges;
- if `lowered=Named(...)`/`final=Named(...)` but the method-define print shows
  `self=TypeParam(...)` (or the lower_impl print is missing entirely), the
  divergence is in the copy/assignment of `current_method_self_type` between
  the impl header and the method-define site.

Commands (env per §1; both runs with `SIMPLE_IMPL_SELF_TYPE_TRACE=1`):

```sh
export PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH
export SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64
P3A=/d/wb/build/phased-selfhost/phase3-a/simple.exe

# git-init'd scratch dir (SCV snapshot path — the DIVERGENT case):
cd /d/wb/build/fx2-git
SIMPLE_IMPL_SELF_TYPE_TRACE=1 "$P3A" native-build --source src --entry src/repro.spl \
  -o build/repro.exe --no-progress 2> /d/wb/build/fx4-trace-git.log
grep 'impl-self-trace' /d/wb/build/fx4-trace-git.log

# non-git scratch dir (known-good baseline):
cd /d/wb/build/fx2-probe/h
SIMPLE_IMPL_SELF_TYPE_TRACE=1 "$P3A" native-build --source src --entry src/repro.spl \
  -o build/repro.exe --no-progress 2> /d/wb/build/fx4-trace-nogit.log
grep 'impl-self-trace' /d/wb/build/fx4-trace-nogit.log
```

Expected trace lines (formats from the fx3 instrumentation):

- `[impl-self-trace] lower_impl module=<path> owner=Sock local_impl_owner=<id|?> lowered=<kind> final=<kind>`
- `[impl-self-trace] method-define module=<path> fn=<name> self=<kind>`

where `<kind>` ∈ `Named(id=…)` / `TypeParam(…)` / `other`. In the git run,
`module=` must be the absolute SCV snapshot path
(`…/build/scv/snapshots/scv-revision-v2-*/src/repro.spl`); in the non-git run
it is the plain source path.

Optional cross-check against the stage-2 producer (prints `Named` on both —
the baseline of correct behavior): rerun the two commands with
`P3A=<stage2-admitted/simple.exe from /d/wb/build/bootstrap/pinned-src/...>`.

## 4. Status at lane budget expiry

Lane budget (~1 h 50 m) expired at ~17:45 KST with P3a still compiling
(ETA ~21:00+ KST per fx3's estimate; 48/1790 objects at 17:09, 0 failed).
Per the wb-lane precedent this lane lands **poll progress only**: no trace
could be captured (the only pre-existing phase3-a binary, 9361e103…, predates
the instrumentation and would print nothing). The driver continues detached;
nothing in /d/wb was cleaned or disturbed.

Next lane (trace-catch):

1. Poll until `grep '[fx3-driver] P3a rc' /d/tmp/fx3/driver.log` returns
   `rc=0` (also `grep -c '=== [P3a] PASS'
   /d/wb/build/phased-selfhost/logs/stage3-a.log`). If the driver died, use the
   one permitted cache-warm restart per the fx3 driver script's own recipe
   (transient failures only — see wb4/diagnosis_07 for the non-transient
   signature that forbids restart).
2. Run §3's trace pair (git dir vs non-git dir, `SIMPLE_IMPL_SELF_TYPE_TRACE=1`)
   against the NEW `/d/wb/build/phased-selfhost/phase3-a/simple.exe`.
3. Verdict rule: if the failing (git) run's `lower_impl` print shows
   `lowered=TypeParam(…)` → `lower_type(impl_.type_)` diverges (impl-header
   resolution on snapshot identity); if it shows `lowered=Named(…)` /
   `final=Named(…)` but `method-define … self=TypeParam(…)` (or the lower_impl
   print is absent) → the `current_method_self_type` copy/assignment between
   impl header and method-define diverges. Append the trace pair + narrowed
   root cause here and in the bug db (append-only), then hand the fix to lane
   fx5 (full P2+P3a rebuild verification).

Fix status: **no source fix landed in fx4** (no trace evidence yet — the
precondition for any fix per the fx2 evidence doc). Bug
`2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays OPEN.
