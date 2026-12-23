# stage-3 MIR divergence — lane fx15: P3a rerun FAILURE CAUGHT — different manifestation, class-level nondeterminism confirmed (2026-12-23)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx14_2026-12-23.md` (fx14:
rc watch, not-reproduced verdict further strengthened; fx12: identical-conditions
determinism rerun launched detached 03:15:57 KST, driver pid 1119).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. Lane mandate

Catch the fx12 detached P3a determinism rerun (driver bash pid **1119**,
`/d/tmp/fx12/driver.log`, marker `[fx12-driver] P3a resume rc=`), execute the
rc-conditional follow-up from fx12 §4, and land. ONE non-draft PR; the parent
merges.

## 2. Rerun identity (unchanged from fx12 §2 / fx13 §2 / fx14 §2)

Driver pid 1119 (`ps -W`; child 1121), launched 2026-12-23T03:15:57+09:00;
invocation `sh scripts/bootstrap/build-phase3-phase4.shs --phase=p3a
--p2-bin=<pinned-08dbcff71e5f .../stage2-admitted/simple.exe>
--win-config=mingw`; p2bin sha256 **c8fdf622dda2f3a79391b02986e324d412badf48ef9f7f7cad6d3dbb52227d33**;
env diagnosis_05/06; /d/wb HEAD **08dbcff71e5f** clean; SCV snapshot identity
**scv-revision-v2-c5eac84d**; preserved phase3-a cache from the failing
fx9/fx11 run. Failing-side counterpart (fx9 driver, /d/tmp/fx9/driver.log):
`[fx9-driver] P3a start … 01:50:17+09:00` → `[fx9-driver] P3a rc=1
2026-12-23T02:58:03+09:00` (1h07m46s; fx11 §3: hir-shard first-error
E-OPTION-UNGUARDED-ASSIGN at compiler.frontend.core.representation_declarations_v1:356:33,
hir round done=58/1790 cached 217→242, failed_modules=1532 BLOCKED cascade, no
binary linked).

## 3. Poll log (lane fx15, 08:10–09:08 KST)

Method: background watcher (20 s cadence) on the driver-log rc marker + `ps -W`
driver aliveness; stage-log tail reads at poll points.

| KST | elapsed | state |
|---|---|---|
| 08:10 | 4h54m | lane open: driver pid 1119 alive (ps -W), no rc line; fresh hir round done=22/1790 cached 220; 9,446 × failed=0 cumulative in stage log |
| 08:19 | 5h03m | hir round completed → mir phase reopened (done=0/1790, task_done=4/6 of cycle, mir_setup:enum_inventory); 0 × failed>0, zero first-compile-errors |
| 08:27 | 5h11m | aop_weave phase complete (48/48) — late-phase task, then ANOTHER full cycle began (hir done=260/1790 cached 1031) |
| 08:37 | 5h21m | unit-tldr pass cycling on snapshot identities; 9,990 × failed=0, 0 × failed>0 |
| 08:46 | 5h30m | mir phase with [mir-slow] dt 2.4–7.9 s modules; still 0 × failed>0 |
| 08:56 | 5h40m | fresh hir round done=17/1790 cached=21 (cache partially rotated); 10,634 × failed=0, 0 × failed>0 |
| 09:05 | 5h49m | **FIRST FAILURE OF THE RERUN**: hir round done=76/1790 cached 494→495, current=lib.nogc_sync_mut.rt_hal.boundary → `[first-compile-error] [typecheck] lib.nogc_sync_mut.rt_hal.boundary: 177:16: E-OPTION-UNGUARDED-ASSIGN: optional value of type 'RtHalProviderRegistry?' assigned to the non-optional type 'RtHalProviderRegistry' without a presence guard` → `[build] phase=hir state=failed … failed=1`; cumulative 10,873 × failed=0, **1 × failed=1 line**; build unwinding (native codegen-pool drain lines follow) |

Total observed before failure: **~24+ full phase rounds across four lanes**
(fx12 + fx13 + fx14 + fx15), 2h32m+ past the fx14 close, all on the identical
(binary c8fdf622, sources 08dbcff71e5, env diagnosis_05/06, snapshot c5eac84d,
preserved cache) input state that produced the fx11 death at 1h07m46s.

## 4. Failure + verdict — DIFFERENT manifestation → capture + diagnose (fx12 §4 branch 3)

Driver rc line: **not yet written at this lane's landing cutoff** — after the
09:05 first-compile-error the orchestrator entered the same in-run retry/unwind
path fx11 documented (hir phase restarted 09:19, done=139/1790 cached=808,
failed=0 in the fresh round line; the fx11-identical path exits rc=1 after the
retry reproduces/fails the aggregate). The failure itself is captured
(hir phase state=failed, failed=1, first-compile-error quoted above) and is
sufficient to execute the rc-conditional branch: the rerun FAILED with a
different manifestation than fx11 — capture + diagnose (fx12 §4 branch 3):

| | fx9/fx11 failing run | fx12 rerun (this lane) |
|---|---|---|
| wall-clock at failure | 1h07m46s | ~5h49m (03:15:57 → ~09:05) |
| phase / round | hir-shard file-worker, hir round done=58/1790 cached 217→242 | hir phase, round done=76/1790 cached 494→495 |
| first error | E-OPTION-UNGUARDED-ASSIGN at compiler.frontend.core.representation_declarations_v1:356:33 (RepresentationManifestV1? option-to-option) | E-OPTION-UNGUARDED-ASSIGN at lib.nogc_sync_mut.rt_hal.boundary:177:16 (RtHalProviderRegistry? → RtHalProviderRegistry) |
| error class | E-OPTION-UNGUARDED-ASSIGN | **same class** |

**Nondeterminism verdict: CONFIRMED at the class level.** The identical
invocation (byte-identical p2bin c8fdf622, byte-identical /d/wb sources,
diagnosis_05/06 env, same SCV snapshot identity scv-revision-v2-c5eac84d, the
same preserved warm cache) failed TWICE in two runs at **different modules,
different hir-round shapes, and different wall-clock points**, while sailing
through the exact phase/round family that produced the fx11 death more than
twenty times across four observation lanes. The failure is therefore **not a
deterministic function of (binary, sources, env, cache)** — it is a
round/state-dependent mis-execution, exactly the fx11 §3/§4 reframing, now
with two distinct manifestations as direct evidence.

**Diagnosis.** Both manifestations are the E-OPTION-UNGUARDED-ASSIGN class,
which has a source-level cause identified by the SimpleOS CI lane (bug-shard
entry 15, `typecheck_presence_facts_leak_across_functions_2026-12-23`): the
type checker keeps presence facts about a module global after the function
that proved them, so a later function reading the same global can see a
stale non-optional fact and reject a guarded assignment. Entry 15's CI
reproduction hits the same line in 2/2 deterministic Linux x86_64 builds of a
different (CI) lineage; on the Windows stage-2-produced P3a frontend the leak
manifests at **whichever module/round happens to first reuse the stale fact
after the proving function's scope closed** — hence the schedule-dependent
line and the schedule-dependent death (1h07m vs 5h49m). This also reconciles
the fx12 §4 branch semantics: rc=1-same-error ("deterministic after all") is
refuted not by rc=0 but by the rerun failing at a *different* line after
*passing* the original line's module repeatedly (representation_declarations_v1
compiled clean in every observed rerun round — it is in the cached set of the
failing round's earlier passes).

**Consequences / follow-up (fx12 §5, adjusted):**
1. The fx12 §5 instrumented-rebuild path is now **obsolete as designed** (it
   targeted reproducing the fx11 line deterministically). The standing tool is
   instead entry 15's source-level fix for the presence-facts leak
   (`typecheck_presence_facts_leak_across_functions_2026-12-23`); the
   fx12-landed E-OPTION-UNGUARDED-ASSIGN emitter instrumentation
   (SIMPLE_OPT_GUARD_TRACE=1 + span-file filter, entry 13) remains available to
   confirm the stale-fact signature on a rebuilt binary.
2. **fx7 §3 trace pair: still gated** — no phase3-a/simple.exe was linked in
   either run (both failed before link). The TypeParam-self divergence (the
   original defect of this bug record, fx2) therefore still lacks its trace
   verdict; it remains queued behind a P3a binary. Preconditions stay staged
   (`/d/tmp/fx3/fx7-trace.sh` sha256
   95002d25ce4fbddf3455d4eac81e5cdd82a6f5ceb10c5799e7fb50182e546df3;
   /d/wb/build/fx2-git still git-init'd; /d/wb/build/fx2-probe/h still
   non-git; both carry src/repro.spl).
3. Next P3a attempt should build from a stage-2 that includes the
   presence-facts-leak fix; until then P3a (and P3b/P4a/P4b) remain blocked
   by the same defect family.

## 5. Landing

Landed this lane: (a) §3 poll table 08:10–09:08 KST ending in the failure
catch; (b) §4 the rc=1-different capture, the side-by-side divergence table,
the class-level nondeterminism confirmation, the entry-15-based diagnosis, and
the adjusted follow-up; (c) the trace-pair gate status with re-verified
preconditions. Append-only bug-db investigation-log entry 17 and rows 919/929
fx15 annotations, both `.sdn` manifests resealed. No source fix landed in
fx15. The fx12 driver (pid 1119) was still unwinding the in-run retry at
landing (final rc line pending; the fx11-identical path exits rc=1); do NOT
clean /d/wb (the failed run's cache and logs are evidence).

Bug `2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays
OPEN.
