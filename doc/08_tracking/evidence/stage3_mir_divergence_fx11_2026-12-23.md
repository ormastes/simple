# stage-3 MIR divergence — lane fx11: P3a FAILED rc=1 (new typecheck manifestation) + new stage-2 Named-baseline trace (2026-12-23)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx10_2026-12-23.md` (fx10:
fresh P2→P3a build watch, P2 rc=0 01:49:14 KST, P3a started 01:50:17 KST)
← fx9 ← fx8 ← fx7 ← fx5 ← fx4 ← fx2 (trigger).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. Lane mandate

Catch the fx9 detached driver (pid **4476**, `/d/tmp/fx9/driver.log`; stage log
`/d/wb/build/phased-selfhost/logs/stage3-a.log`) P3a rc, run the staged trace
pair (`/d/tmp/fx3/fx7-trace.sh`, exports `SIMPLE_IMPL_SELF_TYPE_TRACE=1` +
`SIMPLE_IMPL_SELF_TYPE_TRACE_FILTER=repro`) against
`/d/wb/build/phased-selfhost/phase3-a/simple.exe`, land THE verdict per the
fx7 §3 / fx8 §3 rule, plus the matching fx8 §5 minimal fix if unambiguous.
Parent lands the PR; do NOT clean /d/wb.

## 2. Poll log (lane fx11, 02:06–02:58 KST)

Method: ~5–10-min cadence polls of `grep '[fx9-driver]' /d/tmp/fx9/driver.log`
+ stage-log tail; driver aliveness via `tasklist //FI "PID eq 4476"`.

| KST | state |
|---|---|
| 02:06 | lane open: P2 rc=0 01:49:14 (fx10), P3a running (pid 4476 alive); stage log in mir phase 1390/1790, `[mir-slow]` events only |
| 02:15 | P3a healthy: new hir round done=97/1790 cached=111, failed=0 |
| 02:25 | pass cycling: unit-tldr `import interface-hir` events on SCV snapshot path (scv-revision-v2-c5eac84d…); failed=0 |
| 02:29 | native codegen-pool active (`ir 16/42 compiler.common.runtime_value_v1`); 928 × failed=0, none >0 |
| 02:39 | hir round done=185/1790 cached=260, failed=0 |
| 02:49 | hir round done=185→, phase3-a/cache live (02:31); no binary yet |
| 02:58:03 | **[fx9-driver] P3a rc=1** — `error: file-worker pool first-error [owner=0/2@0 worker-entry-exit: hir-shard owner=0/2@0 exit=1 without recorded aggregate failure reason]; exit=1 failed_modules=1532` |

## 3. P3a rc=1 — the failure (NEW divergence manifestation, no binary)

P3a (started 01:50:17, **failed 02:58:03, 1h07m46s**, far inside the 4h32m
uninstrumented reference) died in a **hir round** (`done=58/1790 cached 217→242`
at failure). The driver's p2bin was the just-rebuilt instrumented stage-2
(`pinned-08dbcff71e5f …/stage2-admitted/simple.exe`, 99,776,000 bytes,
sha256 **c8fdf622dda2f3a79391b02986e324d412badf48ef9f7f7cad6d3dbb52227d33**).

First compile error (stage3-a.log, line 29290 region — the only
non-BLOCKED failure in the log):

```
[first-compile-error] [typecheck] compiler.frontend.core.representation_declarations_v1: 356:33:
  E-OPTION-UNGUARDED-ASSIGN: optional value of type 'RepresentationManifestV1?'
  assigned to the non-optional type 'RepresentationManifestV1' without a presence guard
[ERROR] phase 3 FAILED
```

- Failing source line (356:33, col 33 = the RHS field access):
  `representation_pending_v1 = s.representation_pending_v1` inside
  `representation_parse_state_install`.
- Both sides are `RepresentationManifestV1?`: the module global is declared
  `var representation_pending_v1: RepresentationManifestV1? = None` (line 22)
  and the struct field `representation_pending_v1: RepresentationManifestV1?`
  (RepresentationParseState, line 322). Option→option assignment is LEGAL;
  the P3a-under-construction typechecker mis-resolved one side as
  non-optional.
- The failing bytes are the SCV snapshot materialization
  (`build/scv/snapshots/scv-revision-v2-c5eac84d…/src/compiler/10.frontend/core/representation_declarations_v1.spl`),
  sha256 **b0b8132fb7aadc7c9968d6d286ec9e2c818f29f3eddffbf548e256fb0bb15857**,
  **byte-identical** (diff + sha256) to `/d/wb/src/.../representation_declarations_v1.spl`
  — the same bytes the SAME stage-2 binary compiled 0-failed in P2 from the
  /d/wb path (1,833/1,833).
- Failure is round/state-dependent: earlier rounds had progressed far past
  this module (mir 1390/1790 at 02:08); the error fired on a re-hir with a
  warm frontend cache, on the snapshot-path identity (fx2 trigger).
- Aggregate: `failed_modules=1532` all BLOCKED cascade
  (`grep "failed module" | grep -v BLOCKED` → zero), `receipts=605
  overlap_proven=true`, `completed_workers=0 failed_workers=3
  peak_live_workers=1/2`, link blocked → **no phase3-a/simple.exe exists**;
  the instrumented P3a trace is NOT runnable. Driver pid 4476 exited after
  recording rc=1.

## 4. Verdict — impl-self trace on the NEW instrumented stage-2 (actual lines)

With no P3a binary, the decisive cheap experiment was run instead: the NEW
instrumented stage-2 binary (c8fdf622, carries the fx9 filter-gated trace
prints compiled in) on the fx2 14-line repro from `/d/wb/build/fx2-git`
(forces SCV snapshot admission — the exact fx2 trigger identity):

```
[impl-self-trace] lower_impl module=D:/wb/build/fx2-git/build/scv/snapshots/scv-revision-v2-80464333…/src/repro.spl owner=Sock local_impl_owner=0 lowered=Named(id=0) final=Named(id=0)
[impl-self-trace] method-define module=… fn=is_valid self=Named(id=0)
[impl-self-trace] method-define module=… fn=set_fd self=Named(id=0)
[mir] 1/1 … module=repro   (rc=1 only at the scratch-repo final native link — environmental, same as fx5)
```

**The NEW stage-2 binary executes the impl-header/self-typing path CORRECTLY
on the snapshot identity** — identical Named baseline to fx5's old stage-2.
Combined with §3, this REFRAMES the root cause: the defect is NOT in how the
stage-2 binary executes the frontend (correct, twice proven), but in
**stage-2 codegen**: the stage-2-produced P3a frontend mis-executes on
snapshot-path identities, and the manifestation depends on the stage-2 build:
old stage-2 (5adc779e) → P3a compiles clean, P3b fails with TypeParam-self
(fx2/wb8); new stage-2 (c8fdf622) → P3a itself fails typecheck with a bogus
E-OPTION-UNGUARDED-ASSIGN (this lane). The fx7 §3 two-branch verdict on the
impl-self path in P3a remains unobtained (no P3a binary ever linked), and the
fx8 §5 fix sketches (impl-self HIR-lowering patches) do NOT address the
observed P3a failure (typechecker option-typing) — no source fix is
unambiguous this lane.

## 5. Fix status / fx12 recipe

No source fix landed in fx11. Recommended next steps (cheapest first):

1. **P3a cache-resume rerun**: `sh scripts/bootstrap/build-phase3-phase4.shs
   --phase=p3 --p2-bin=<c8fdf622 stage2-admitted> --win-config=mingw` with the
   diagnosis_05/06 env (PATH with /c/msys64/clang64/bin first,
   SIMPLE_LLVM_MINGW_ROOT), reusing the preserved phase3-a cache — tests
   whether the typecheck failure is deterministic or round/state-luck; a
   different failure point (or success) is itself diagnostic of a codegen
   non-determinism class.
2. **Instrument the typecheck option-guard emitter** (E-OPTION-UNGUARDED-ASSIGN
   diagnostic site) with module identity + both resolved types, fx9-style
   env-gated + module-path-filtered; rebuild P2+P3a (~70 min + ~4.5 h silent)
   and rerun. This targets the manifestation actually observed.
3. The fx7 §3 impl-self verdict and fx8 §5 sketches stay parked until a P3a
   binary exists again (either from step 1 succeeding, or after a fix lands).

## 6. Landing

Landed this lane: (a) §2 poll table 02:06–02:58 KST with the **P3a rc=1
verdict (02:58:03, 1h07m46s, hir-shard first-error, 1,532 BLOCKED cascade,
no binary)**; (b) §3 first-compile-error analysis with the byte-identity
proof (b0b8132f… == /d/wb/src, same bytes P2 compiled clean) — a NEW, earlier
typecheck manifestation of the stage-3 self-host divergence on SCV
snapshot-path identity; (c) §4 the NEW instrumented stage-2 Named-baseline
trace with actual lines, reframing the defect as stage-2 CODEGEN (the
stage-2 binary itself runs the frontend correctly); (d) §5 fx12 recipe;
(e) append-only bug-db investigation-log entry 12 and rows 919/929 fx11
annotations, both `.sdn` manifests resealed (xxh3).

Bug `2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays
OPEN; no source fix landed in fx11 (no unambiguous fix: the observed P3a
failure is in the typechecker option-typing path, not the fx8 impl-self
sketches' path; no P3a binary for the fx7 §3 verdict). Do NOT clean /d/wb
(phase3-a cache preserved for the fx12 resume test).
