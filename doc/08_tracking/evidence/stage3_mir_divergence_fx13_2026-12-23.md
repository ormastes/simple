# stage-3 MIR divergence — lane fx13: P3a rc watch (rc pending at lane close) + strengthened not-reproduced verdict (2026-12-23)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx12_2026-12-23.md` (fx12:
identical-conditions P3a cache-resume determinism rerun launched detached
03:15:57 KST, driver pid 1119, /d/tmp/fx12/driver.log; not-reproduced within a
1h21m window, rc pending at lane close; rc-conditional follow-up in its §4).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. Lane mandate

Catch the fx12 detached P3a determinism rerun (driver bash pid **1119**,
`/d/tmp/fx12/driver.log`; stage log `/d/wb/build/phased-selfhost/logs/stage3-a.log`),
execute the rc-conditional follow-up from fx12 evidence doc §4 (rc=0 →
NONDETERMINISM CONFIRMED + run the fx7 §3 trace pair on the new
phase3-a/simple.exe; rc=1 same error → deterministic-on-a-different-schedule;
rc=1 different → capture+diagnose), and land. Parent lands the PR; do NOT
clean /d/wb. Open ONE non-draft PR.

## 2. Rerun identity (unchanged from fx12 §2 — same live run)

Driver pid 1119 (`ps -W` — tasklist does NOT match MSYS pids; child 1121), launched
2026-12-23T03:15:57+09:00; invocation `sh scripts/bootstrap/build-phase3-phase4.shs
--phase=p3a --p2-bin=<pinned-08dbcff71e5f .../stage3/x86_64-pc-windows-gnu/stage2-admitted/simple.exe>
--win-config=mingw`; p2bin sha256 **c8fdf622dda2f3a79391b02986e324d412badf48ef9f7f7cad6d3dbb52227d33**;
env diagnosis_05/06; /d/wb HEAD **08dbcff71e5f** clean; SCV snapshot identity
**scv-revision-v2-c5eac84d…**; preserved phase3-a cache from the failing
fx9/fx11 run.

## 3. Poll log (lane fx13, 04:47–05:57 KST)

Method: ~5–10-min cadence polls of the stage-log tail + `grep -c failed=0` +
`grep -cE 'failed=[1-9]'` + first-error grep; driver aliveness via `ps -W`;
rc line grep on `/d/tmp/fx12/driver.log`.

| KST | elapsed | state |
|---|---|---|
| 04:47 | 1h31m | driver pid 1119 + child 1121 alive; native_compile 48-module unit task_done=5/6, failed=0; 3,393 × failed=0, 0 × failed>0 |
| 04:51 | 1h35m | SCV decode 20000/21930 (fresh decode pass); 3,400 × failed=0 |
| 04:59 | 1h44m | fresh hir round done=40/1790 cached=242 failed=0; unit-tldr import interface-hir on the SAME snapshot path; 3,766 × failed=0 |
| 05:06 | 1h51m | mir round active (mir-slow dt 2–3s); 4,331 × failed=0 |
| 05:12 | 1h57m | unit-tldr [tldr-fallback] on snapshot compiler frontend modules; 4,362 × failed=0 |
| 05:18 | 2h03m | hir round done=99/1790 cached=500; 4,759 × failed=0 |
| 05:23 | 2h07m | hir round done=174/1790 cached=758 (elapsed 663s); 5,018 × failed=0 |
| 05:28 | 2h12m | mir round (struct_prescan, elapsed 906s); 5,344 × failed=0 |
| 05:33 | 2h17m | NATIVE codegen-pool ir 46/47 (compiler.semantics.layer_call_wiring); 5,358 × failed=0 |
| 05:38 | 2h22m | NATIVE codegen-pool ir 6/18 (compiler.types.type_infer.generic_calls); 5,383 × failed=0 |
| 05:43 | 2h27m | unit-tldr import interface-hir cycling on snapshot path; 5,616 × failed=0 |
| 05:47 | 2h32m | fresh hir round done=184/1790 cached=803 (elapsed 819s); 5,946 × failed=0 |
| 05:52 | 2h37m | hir round done=184/1790 cached=803 → 205/1790 cached=877 (elapsed 1077s); 6,040 × failed=0 |
| 05:57 | 2h41m | hir round continuing done=205/1790; **6,121 × failed=0, 0 × failed>0, zero first-compile-error events, driver pid 1119 alive, NO rc line, NO phase3-a/simple.exe yet** |

## 4. rc + nondeterminism verdict — rc PENDING at lane close (05:57 KST, 2h41m elapsed)

The rerun had NOT reached rc by this lane's landing cutoff. What the 1h10m
fx13 observation window adds on top of fx12's 1h21m window:

- The run completed **multiple further full phase cycles** past fx12's close
  (hir 174 → mir → NATIVE codegen → unit-tldr → fresh hir 205/1790 cached 877),
  all on the SAME SCV snapshot identity (scv-revision-v2-c5eac84d) that produced
  the fx11 death, with **6,121 × failed=0, zero failed=N>0, and zero
  first-compile-error events** — now **1h34m+ past the original 1h07m46s
  failure point** (fx11: hir-shard first-error E-OPTION-UNGUARDED-ASSIGN at
  representation_declarations_v1:356:33, hir round done=58/1790 cached 217→242).
- The fx12 §4 "not reproduced / nondeterminism-leaning" verdict is unchanged
  and substantially strengthened: the bogus typecheck has not fired in any of
  the ~10 phase rounds observed across two lanes (fx12 + fx13), in the same
  round family (warm-cache re-hir rounds) that produced it the first time.

**Nondeterminism verdict: NOT YET CONFIRMED — still leaning nondeterministic,
final verdict awaits rc** (per fx12 §4's caution: a later round could still
fail). The rc-conditional follow-up stands for the next lane, unchanged:

- **rc=0** → NONDETERMINISM CONFIRMED (same invocation that failed at 1h07m
  now passes): land that verdict; then run the fx7 §3 trace pair
  (`/d/tmp/fx3/fx7-trace.sh`: SIMPLE_IMPL_SELF_TYPE_TRACE=1 +
  FILTER=repro; DIVERGENT=/d/wb/build/fx2-git, BASELINE=/d/wb/build/fx2-probe/h;
  binary /d/wb/build/phased-selfhost/phase3-a/simple.exe; verdict rule fx8 §3:
  lowered=TypeParam(…) → lower_type impl-header divergence; Named/final=Named
  with local_impl_owner=-1 or method-define self=TypeParam(…) →
  current_method_self_type copy/assignment divergence; fx5/fx11 Named-baseline:
  lowered=Named(id=0) final=Named(id=0) local_impl_owner=0,
  self=Named(id=0)) → land THE divergence verdict or the clean-bill.
- **rc=1, same first error** → deterministic after all (cache-warm state
  mattered); land with both logs; the instrumented rebuild path (fx12 §5) is
  next.
- **rc=1, different error** → capture + diagnose.
- **driver died without rc** → diagnose /d/tmp/fx12/{driver,p3a}.log.

Preconditions verified this lane for the rc=0 branch: `/d/tmp/fx3/fx7-trace.sh`
staged and unchanged; `/d/wb/build/fx2-git` still git-init'd (divergent case),
`/d/wb/build/fx2-probe/h` still non-git (baseline case); both still carry
`src/repro.spl`.

## 5. fx7 §3 trace pair — NOT RUN (gated on rc=0 + linked binary)

No phase3-a/simple.exe exists yet (the link step has not been reached), and
the trace pair is only meaningful against the NEW binary. Nothing else blocks
it; §4 lists the exact recipe and the preconditions verified this lane.

## 6. Landing

Landed this lane: (a) §3 full poll table 04:47–05:57 KST (14 polls, 2h41m of
observation); (b) §4 the strengthened not-reproduced / nondeterminism-leaning
verdict with the rc-conditional follow-up restated and trace preconditions
verified; (c) §5 the explicit trace-pair gate status. Append-only bug-db
investigation-log entry 14 and rows 919/929 fx13 annotations, both `.sdn`
manifests resealed (xxh3). No source fix landed (no new divergence evidence;
the fx12 emitter instrumentation remains the standing tool). The fx12 driver
(pid 1119) keeps running — do NOT clean /d/wb.

Bug `2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays
OPEN.
