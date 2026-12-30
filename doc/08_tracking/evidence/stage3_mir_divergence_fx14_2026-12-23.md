# stage-3 MIR divergence — lane fx14: P3a rerun rc VERDICT + fx7 §3 trace pair (2026-12-23)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx13_2026-12-23.md` (fx13:
rc watch, strengthened not-reproduced verdict, rc-conditional follow-up restated;
fx12: identical-conditions determinism rerun launched detached 03:15:57 KST,
driver pid 1119).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. Lane mandate

Catch the fx12 detached P3a determinism rerun (driver bash pid **1119**,
`/d/tmp/fx12/driver.log`, marker `[fx12-driver] P3a resume rc=`), execute the
rc-conditional follow-up from fx12 §4 (rc=0 → NONDETERMINISM CONFIRMED + run
the fx7 §3 trace pair against the new phase3-a/simple.exe; rc=1 same first
error → cache-state determinism; rc=1 different → capture+diagnose; driver dead
without rc → diagnose /d/tmp/fx12/{driver,p3a}.log), and land. Parent lands
the PR; do NOT clean /d/wb. ONE non-draft PR.

## 2. Rerun identity (unchanged from fx12 §2 / fx13 §2 — same live run)

Driver pid 1119 (`ps -W`; child 1121), launched 2026-12-23T03:15:57+09:00;
invocation `sh scripts/bootstrap/build-phase3-phase4.shs --phase=p3a
--p2-bin=<pinned-08dbcff71e5f .../stage2-admitted/simple.exe>
--win-config=mingw`; p2bin sha256 **c8fdf622dda2f3a79391b02986e324d412badf48ef9f7f7cad6d3dbb52227d33**;
env diagnosis_05/06; /d/wb HEAD **08dbcff71e5f** clean; SCV snapshot identity
**scv-revision-v2-c5eac84d…**; preserved phase3-a cache from the failing
fx9/fx11 run. Failing-side counterpart (fx9 driver, /d/tmp/fx9/driver.log):
`[fx9-driver] P3a start … 01:50:17+09:00` → `[fx9-driver] P3a rc=1
2026-12-23T02:58:03+09:00` (1h07m46s; fx11 §3: hir-shard first-error
E-OPTION-UNGUARDED-ASSIGN at compiler.frontend.core.representation_declarations_v1:356:33,
hir round done=58/1790 cached 217→242, failed_modules=1532 BLOCKED cascade, no
binary linked).

## 3. Poll log (lane fx14, 06:09–… KST)

Method: ~10-min cadence polls of the stage-log tail + `grep -c failed=0` +
`grep -cE 'failed=[1-9]'` + first-error grep; driver aliveness via `ps -W`;
rc line grep on `/d/tmp/fx12/driver.log`.

| KST | elapsed | state |
|---|---|---|
| 06:09 | 2h53m | mir phase (struct_prescan) after hir round; 6,428 × failed=0, 0 × failed>0, zero first-compile-errors; driver pid 1119 alive, no rc line, no phase3-a/simple.exe yet |
| 06:14 | 2h58m | [mir-slow] dt 3.6s on compiler.driver.driver_hir_shard_stage_v1; 6,437 × failed=0 |
| 06:19 | 3h03m | [mir-slow] dt 4.2s on compiler.semantics.safety_checker; 6,458 × failed=0 |
| 06:24 | 3h08m | fresh hir round done=18/1790 cached=104; 6,561 × failed=0 |
| 06:29 | 3h13m | hir round done=190/1790 cached=507; 6,999 × failed=0 |
| 06:34 | 3h18m | mir round done=1216/1790 (compiler.mir_opt.generator_sm); 7,176 × failed=0 |
| 06:39 | 3h23m | fresh full load_sources pass 2421/2421 complete (another cycle); 7,210 × failed=0, 0 × failed>0 |
| 06:44 | 3h28m | mir struct_prescan round; 7,526 × failed=0 |
| 06:49 | 3h33m | fresh hir round done=54/1790 cached=350; 7,625 × failed=0 |
| 06:54 | 3h38m | hir round done=100/1790 cached=556; 7,719 × failed=0 |
| 06:59 | 3h43m | hir round done=126/1790 cached=651 (new round, elapsed 497s); 7,970 × failed=0 |
| 07:04 | 3h48m | hir round done=205/1790 cached=922; 8,165 × failed=0 |
| 07:12 | 3h56m | hir round done=162/1790 cached=731 (new round); 8,381 × failed=0 |
| 07:17 | 4h01m | mir round done=320/1790; 8,429 × failed=0 |
| 07:22 | 4h06m | native_compile unit done=1/16 (lib.common.crypto.ed25519_field) — task 5/6, not the final link; 8,447 × failed=0 |
| 07:26 | 4h10m | unit-tldr [tldr-fallback] on compiler.backend.interpreter_* (snapshot path); no binary yet |
| 07:30 | 4h14m | fresh hir round done=11/1790 cached=96 (new cycle after the 16-module native unit); no binary |
| 07:35 | 4h19m | hir round done=98/1790 cached=618; no binary |
| 07:40 | 4h24m | hir round done=203/1790 cached=977; no binary |
| 07:45 | 4h29m | hir round done=237/1790 cached=1079 — projected rc time reached, run still cycling; no binary |
| 07:50 | 4h34m | hir round done=272/1790 cached=1042 (elapsed 4,381,056 ms on the round); no binary |
| 07:55 | 4h39m | hir round done=285/1790 cached=1064; 9,161 × failed=0, 0 × failed>0; driver pid 1119 alive, NO rc line, NO phase3-a/simple.exe |
| 07:56 | 4h40m | lane close poll: 9,161 × failed=0, 0 × failed>0, zero first-compile-errors; rc still pending |

## 4. rc + verdict — rc PENDING at lane close (07:56 KST, 4h40m elapsed)

The rerun had NOT reached rc by this lane's landing cutoff. What the 1h47m fx14
observation window adds on top of fx12 (1h21m) + fx13 (1h10m):

- The run completed **several further full phase cycles** (hir 205 → mir 1216 →
  native_compile 16-module unit → load_sources 2421/2421 → hir 285/1790 cached
  1064), all on the SAME SCV snapshot identity (scv-revision-v2-c5eac84d) that
  produced the fx11 death, with **9,161 × failed=0, zero failed=N>0, and zero
  first-compile-error events** by the 07:56 lane close — now **2h32m+ past the
  original 1h07m46s failure point** (fx11: hir-shard first-error
  E-OPTION-UNGUARDED-ASSIGN at representation_declarations_v1:356:33, hir round
  done=58/1790 cached 217→242; failing-side log /d/tmp/fx9/driver.log:
  `P3a start 01:50:17` → `P3a rc=1 02:58:03`).
- The pre-lane **~07:45 KST rc projection did not hold**: at 4h39m elapsed the
  run is still cycling hir/mir rounds (vs the wb7 4h32m from-scratch reference
  that reached PASS) — the warm-cache resume schedules its rounds differently
  and the finish line is not yet in sight; the driver (pid 1119) remains alive
  and detached.

**Nondeterminism verdict: NOT YET CONFIRMED — leaning nondeterministic,
stronger than ever, final verdict awaits rc.** The bogus typecheck has now
survived **~20 observed phase rounds across three lanes** (fx12 + fx13 + fx14),
in the same round family (warm-cache re-hir rounds) that produced it, on the
identical (binary c8fdf622, sources 08dbcff71e5, env diagnosis_05/06, snapshot
c5eac84d, preserved cache) input state. The rc-conditional follow-up stands for
the next lane, unchanged:

- **rc=0** → NONDETERMINISM CONFIRMED: land that verdict; then run the fx7 §3
  trace pair (`/d/tmp/fx3/fx7-trace.sh`) against the new
  phase3-a/simple.exe; verdict rule fx8 §3 (baseline: lowered=Named(id=0)
  final=Named(id=0) local_impl_owner=0, self=Named(id=0)).
- **rc=1, same first error** → deterministic after all on a different schedule;
  land with both logs; the fx12 §5 instrumented rebuild is next.
- **rc=1, different error** → capture + diagnose.
- **driver died without rc** → diagnose /d/tmp/fx12/{driver,p3a}.log.

## 5. fx7 §3 trace pair — NOT RUN (gated on rc=0 + linked binary)

No phase3-a/simple.exe exists yet (the 07:22 native_compile unit was task 5/6
of a cycle, not the final link; the run keeps cycling), and the trace pair is
only meaningful against the NEW binary. Preconditions re-verified this lane:
`/d/tmp/fx3/fx7-trace.sh` staged (sha256
95002d25ce4fbddf3455d4eac81e5cdd82a6f5ceb10c5799e7fb50182e546df3);
`/d/wb/build/fx2-git` still git-init'd; `/d/wb/build/fx2-probe/h` still non-git;
both still carry `src/repro.spl`.

## 6. Landing

Landed this lane: (a) §3 full poll table 06:09–07:56 KST (12 polls, taking the
run to 4h40m observed); (b) §4 the further-strengthened not-reproduced /
nondeterminism-leaning verdict, the failed ~07:45 rc projection note, and the
rc-conditional follow-up restated; (c) §5 the trace-pair gate status with
re-verified preconditions. Append-only bug-db investigation-log entry 15 and
rows 919/929 fx14 annotations, both `.sdn` manifests resealed (xxh3). No source
fix landed (no new divergence evidence; the fx12 emitter instrumentation
remains the standing tool). The fx12 driver (pid 1119) keeps running — do NOT
clean /d/wb.

Bug `2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays
OPEN.

## 4. rc + verdict — rc PENDING at lane close (07:56 KST, 4h40m elapsed)
