# stage-3 MIR divergence — lane fx9: measured cutover, trace now module-filtered, fresh P2→P3a launched (2026-12-23)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx8_2026-12-22.md` (fx8)
← fx7 ← fx6 ← fx5 (stage-2 Named-baseline + verdict rule) ← fx4 ← fx2 (trigger).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. Lane mandate

Measure the fx3 detached instrumented P3a (driver nohup bash pid **14656**,
`/d/tmp/fx3/driver.log`; stage log `/d/wb/build/phased-selfhost/logs/stage3-a.log`,
started 2026-12-22 16:51 KST) precisely, decide with data (ETA < ~75 min →
keep polling; else cut over), and on the cutover branch: kill the driver,
gate the `SIMPLE_IMPL_SELF_TYPE_TRACE` eprints behind a module-path env filter
(minimal edit, silent by default), commit, sync `/d/wb` to the new HEAD, and
launch a fresh detached P2→P3a rebuild. Land the measurement + cutover as a PR.
The trace pair itself (`/d/tmp/fx3/fx7-trace.sh`, fx7 §3 recipe, fx5
Named-baseline, fx7 §3 verdict rule) runs against whichever P3a binary exists
next; it was NOT runnable this lane.

## 2. Measurement and decision (00:17–00:23 KST)

Method: two `phase=… done=… total=… elapsed_ms=…` samples from stage3-a.log
15 min apart (per lane mandate), plus the log's own inter-line deltas.
Driver pid 14656 alive at first check (`tasklist //FI "PID eq 14656"`); no
`[fx3-driver] P3a rc` line in the driver log; no `phase3-a/simple.exe`.

| Sample | KST | done/total | elapsed_ms | derived rate |
|---|---|---|---|---|
| A | 00:17:48 | 73/1790 | 814,888 | — |
| B | 00:22:55 | 102/1790 | 1,081,542 | 29 units / 266.7 s = **6.5 modules/min** |

Corroborating in-log delta (same phase window): done 67→73 over 79.6 s =
4.5/min. fx8's window-wide estimate was 14–21 modules/min; the 00:17–00:23
window is slower (~21st full hir pass, `cached` climbing 509→659, `failed=0`
throughout, so the build was healthy, not stuck). Even at the optimistic
14/min: remaining 1,688 → **~2.0 h**; at the measured 6.5/min: **~4.3 h**.
Both are far past the ~75-min keep-polling bar, and past this lane's budget
(compare: uninstrumented reference 4h32m total, already exceeded by the
instrumented run at 7h31m elapsed with no binary).

Log-size evidence for the accepted hypothesis: stage3-a.log is **13.6 MB** of
mostly `[unit-tldr] import interface-hir hit path=…` stderr flood lines; the
fx3 trace eprints (one per impl header + one per method define) ride the same
stderr stream across the 1,790-module rounds.

**Decision: CUTOVER.** Kill at 00:24 KST: `taskkill //F //T` on driver
bash 14656, the P3a script sh 19612 (reparented to pid 720 — caught
explicitly), and the live compiler chain simple.exe 2512→14408→520 (children
of 19612). All confirmed terminated; no `simple.exe`/`clang`/`lld` build
processes remain.

## 3. The cutover (source change)

Gate both trace eprints behind a module-path filter, in addition to the
existing `SIMPLE_IMPL_SELF_TYPE_TRACE=1` master switch:

- `src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl` —
  `hir_impl_self_type_trace_enabled(module_filename)` now requires
  `SIMPLE_IMPL_SELF_TYPE_TRACE_FILTER` to be **set and a substring of the
  module path** (`.contains`); the `lower_impl` call site passes
  `self.module_filename`.
- `src/compiler/20.hir/hir_lowering/_Items/declaration_lowering.spl` —
  `hir_lower_self_type_trace_enabled(module_filename)` same gating; the
  method-define call site passes `self.module_filename`.

With the filter unset (every bootstrap build) the trace is completely silent —
zero stderr I/O, uninstrumented build speed — while the trace stays compiled
into P3a, so the decisive repro run only needs
`SIMPLE_IMPL_SELF_TYPE_TRACE=1 SIMPLE_IMPL_SELF_TYPE_TRACE_FILTER=repro`
('repro' matches `src/repro.spl` in both `/d/wb/build/fx2-git` and
`/d/wb/build/fx2-probe/h`). The staged script `/d/tmp/fx3/fx7-trace.sh` was
updated in place to export the filter. Env reads in the hot path are two
`rt_env_get`/`hir_lower_env_get` calls per impl header + method define — cheap
next to the removed eprint flood.

Verification: a standalone `check src/compiler` with the pinned 0c4426e0
stage-2-admitted binary was attempted but is not usable on a dirty worktree —
the binary is SCV-admission-gated and failed cold-HIR receipt capture
(`cold-hir-module-source-mismatch`, it checked `compiler.__init__` from an SCV
snapshot root, not the working tree). Compile verification therefore rides on
the fresh P2 rebuild, which compiles all 1833 modules from source and fails
within minutes if the edit is malformed (P2 parse/lowering progress is visible
in `/d/tmp/fx9/p2.log` from the start).

## 4. Fresh P2→P3a rebuild (launched detached 2026-12-23)

`/d/wb` synced (detached checkout, clean, caches preserved — NOT cleaned) to
this lane's commit; driver `/d/tmp/fx9/p2_p3a_driver.sh` launched with
nohup+disown (env per diagnosis_05/06; `--invalidate-cache=stage2` because the
compiler source changed; trace envs intentionally NOT exported). Expected:
P2 ~70 min warm, P3a ~4.5 h at uninstrumented speed. Poll for the next lane:
`grep '[fx9-driver] P3a rc' /d/tmp/fx9/driver.log`; stage log
`/d/wb/build/phased-selfhost/logs/stage3-a.log`; transcripts
`/d/tmp/fx9/p2.log`, `/d/tmp/fx9/p3a.log`.

## 5. Trace verdict

STILL PENDING — no P3a binary exists yet from this lane (P2+P3a ≈ 5.5–6 h).
All preconditions stand and are now cheaper to exercise: filter-gated
instrumented P3a incoming, fx5 Named-baseline, fx2 toggle-isolated trigger,
staged verified script (`/d/tmp/fx3/fx7-trace.sh`, filter export added).
Next lane on `[fx9-driver] P3a rc=0`: run the trace pair and land the verdict
per fx7 §3 (lowered=TypeParam → lower_type branch; Named/final=Named with
local_impl_owner=-1 or method-define self=TypeParam → copy/assignment branch),
then apply the matching fx8 §5 minimal fix sketch.

## 6. Landing

Landed this lane: (a) §2 measurement (two samples + log-size evidence) and the
cutover decision; (b) §3 minimal filter gating in the two trace sites;
(c) §4 fresh detached P2→P3a launch + updated staged trace script; (d)
append-only bug-db investigation-log entry 10 and rows 919/929 fx9
annotations, both .sdn manifests resealed (xxh3); (e) this evidence doc.

Bug `2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays
OPEN; no root-cause source fix landed in fx9 (the cutover removes the
measurement obstacle; the verdict + fix remain for the next lane per §5).
Do NOT clean /d/wb.
