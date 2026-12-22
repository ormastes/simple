# stage-3 MIR divergence — lane fx8: P3a trace-catch (verdict pending, instrumented build overran the lane window) (2026-12-22)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx7_2026-12-22.md` (fx7)
← fx6 ← fx5 (stage-2 Named-baseline + verdict rule) ← fx4 ← fx2 (trigger).
Instrumentation: commit `58519dad7fe` (`SIMPLE_IMPL_SELF_TYPE_TRACE=1`).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. Lane mandate

Catch the fx3 detached instrumented P3a (driver nohup bash pid **14656**,
`/d/tmp/fx3/driver.log`; stage log `/d/wb/build/phased-selfhost/logs/stage3-a.log`),
run the staged trace pair (`/d/tmp/fx3/fx7-trace.sh`, verified identical to the
fx4 evidence doc §3 recipe: same env, same repro dirs, same P3A path, adds a
sha256 of the binary and a `no record identity|mir]` tail grep), and land the
verdict per the fx5/fx7 rule — plus the minimal `src/compiler` fix if
unambiguous. Parent lands the PR; do NOT clean /d/wb.

## 2. P3a poll log (lane fx8, 22:14–23:35 KST)

Method: blocking 60 s-cadence watcher on `grep '[fx3-driver] P3a rc'
/d/tmp/fx3/driver.log` + driver aliveness via `tasklist //FI "PID eq 14656"`
(armed 22:21 KST as background task; never fired within the window). Stage-log
progress via `phase=… done=…/1790 cached=…` tails. Driver pid 14656 alive at
every check; **zero failed objects in every phase throughout the window**
(`grep -o 'failed=[0-9]*' | sort | uniq -c` → 6,079× failed=0, no failed=N>0).

| KST | P3a state (stage3-a.log) | failed |
|---|---|---|
| 22:14 | lane handoff state (fx7): hir/mir rounds cycling, 5h16m+ elapsed, 0 failed everywhere | 0 |
| 22:20 | P3a running (driver alive); no rc line | 0 |
| 22:24 | hir round: done=58/59, cached=438 | 0 |
| 22:28 | unit-tldr `import interface-hir` events on SCV snapshot path | 0 |
| 22:35 | new mir round (total=1,549 then 1,790); unit-tldr events 7,727 cumulative | 0 |
| 22:42 | hir round: done=60/1790, cached=445; 19 load_sources passes, 18 native_staged passes so far | 0 |
| 22:49 | native_compile/native_staged round: done=1,344→1,472/1790 | 0 |
| 22:53 | new hir round opens (done=61/1790) — pass 20 begins | 0 |
| 22:59 | hir: done=147/1790, cached=476 | 0 |
| 23:03 | hir: done=157/1790, cached=476 | 0 |
| 23:12 | hir: done=157/1790, cached=508; log live (~2.6 KB/20 s), current=compiler.backend.linker | 0 |
| 23:19 | pass 21 opens (load_sources elapsed_ms=0; 21st full pass) | 0 |
| 23:28 | pass 21 in mir phase: done=141/1790, failed=0; [mir-slow] events on compiler.backend.linker | 0 |
| 23:35 | **landing decision: no `[fx3-driver] P3a rc` line; driver pid 14656 alive; lane lands poll progress per procedure** | 0 |

Key observation: the instrumented P3a **overran the lane window a second
time**. The uninstrumented reference took 4h32m; at 23:35 KST the instrumented
build is at ~6h44m elapsed and opened its 20th full load_sources/hir pass at
~22:52 — hir throughput is only ~14–21 modules/min (the fx3 trace eprints, one
per impl header + one per method-define, add heavy stderr I/O across the
1,790-module rounds; fx7's overrun hypothesis confirmed quantitatively). The
build remains healthy (log live, cache monotonic, 0 failed), not stuck. rc is
projected no earlier than ~00:30–01:00 KST, past the lane's landing deadline.

## 3. Trace pair recipe (UNCHANGED — ready to run the moment rc lands)

Staged script: `/d/tmp/fx3/fx7-trace.sh` (verified against fx4 evidence doc §3
and fx7 doc §3: env per diagnosis_05/06, `SIMPLE_IMPL_SELF_TYPE_TRACE=1`,
DIVERGENT case `cd /d/wb/build/fx2-git`, BASELINE case `cd
/d/wb/build/fx2-probe/h`, binary `/d/wb/build/phased-selfhost/phase3-a/simple.exe`;
the script additionally prints `ls -la` + `sha256sum` of the binary and greps
`no record identity|mir]` tails). Baseline (fx5 stage-2, correct):
`lowered=Named(id=0) final=Named(id=0) local_impl_owner=0`;
`method-define self=Named(id=0)`.

Verdict rule (fx7 §3): on the failing (git/snapshot) run,
`lowered=TypeParam(…)` in the lower_impl print → `lower_type(impl_.type_)`
diverges (impl-header resolution on snapshot identity);
`lowered=Named/final=Named` with `local_impl_owner=-1` (module-keyed lookup
miss at trait_impl_lowering.spl:384) **or** `method-define self=TypeParam(…)`
(or the lower_impl print absent) → the `current_method_self_type`
copy/assignment between impl header (trait_impl_lowering.spl:438) and
method-define read (declaration_lowering.spl:139) diverges.

## 4. Verdict

STILL PENDING — the instrumented P3a binary does not exist yet
(`/d/wb/build/phased-selfhost/phase3-a/` contains only link-command tmp files
from the earlier uninstrumented run), and the trace is only runnable against
the NEW binary. All preconditions stand: same-driver instrumented binary
incoming (fx4 methodology note), fx5 Named-baseline, fx2 toggle-isolated
trigger, staged verified script.

## 5. Fix status

No source fix landed in fx8: the precondition for any fix (the P3a trace
evidence per the fx2 evidence doc) is still unmet. Candidate minimal fixes
prepared for the verdict lane, one per branch of the verdict rule:

- **lower_type branch**: extend the owner-identity replacement at
  trait_impl_lowering.spl:389-396 to also rebuild `TypeParam(owner_name)` →
  `Named(local_impl_owner, [])` when the module-local lookup hit (the header
  names the owner; keep specialization args from the parsed type).
- **copy/assignment branch**: stop carrying the lowered impl type through the
  mutable `current_method_self_type` field into `lower_function` — pass the
  owner `SymbolId` (already computed at trait_impl_lowering.spl:438-442) as an
  explicit `lower_function` parameter and qualify `fn_symbol_name` from it at
  declaration_lowering.spl:139-144.

Full-rebuild verification (P2+P3a+P3b, ~5 h+) is flagged for lane fx9 in both
cases; the instrumentation should be REMOVED or made cheaper (single
aggregate eprint per module) before that rebuild, or the same overrun
recurs.

## 6. Landing

Landed this lane: (a) §2 poll table 22:14–23:35 KST with the quantified
instrumentation-overrun observation, (b) unchanged verified trace script +
verdict rule (§3), (c) prepared two-branch minimal-fix sketches (§5), (d)
append-only bug-db investigation-log entry 9 and rows 919/929 fx8 annotations,
both .sdn manifests resealed (xxh3). Watcher note for the next lane: the
60 s-cadence background watcher from this lane expires ~00:11 KST; re-arm or
poll `grep '[fx3-driver] P3a rc' /d/tmp/fx3/driver.log` directly.

Bug `2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays
OPEN; no source fix landed in fx8 (no P3a trace evidence yet — the
precondition for any fix per the fx2 evidence doc). Do NOT clean /d/wb.
