# stage-3 MIR divergence — lane fx12: P3a cache-resume DETERMINISM CHECK + option-assign emitter instrumentation (2026-12-23)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx11_2026-12-23.md` (fx11:
P3a rc=1 02:58:03 KST, bogus E-OPTION-UNGUARDED-ASSIGN at
compiler.frontend.core.representation_declarations_v1:356:33 from the SCV
snapshot path; fx12 recipe in its §5).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. Lane mandate

Rerun P3a from the preserved phase3-a cache (fx11 §5 step 1) with the SAME
pinned stage-2 binary and env as the failing fx9/fx11 run — a determinism
check on the round/state-dependent typecheck failure. Verdict branches: same
first error = DETERMINISTIC → instrument the E-OPTION-UNGUARDED-ASSIGN emitter
fx9-style (env-gated + module-path-filtered), rebuild P2→P3a, land the
instrumentation PR; P3a passes = NONDETERMINISTIC (stage-2 codegen
nondeterminism — major finding); different failure = capture and diagnose.
Parent lands the PR; do NOT clean /d/wb.

## 2. Rerun setup (identical-conditions proof)

- Driver: `/d/tmp/fx12/p3a_resume_driver.sh`, nohup+disown, launched
  2026-12-23T03:15:57+09:00 (bash pid 1119; survives this session; aliveness
  verified via `ps -W` — note `tasklist //FI` does not match MSYS bash pids).
- Invocation: `sh scripts/bootstrap/build-phase3-phase4.shs --phase=p3a
  --p2-bin=<pinned-08dbcff71e5f .../stage3/x86_64-pc-windows-gnu/stage2-admitted/simple.exe>
  --win-config=mingw` — byte-identical to the fx9 driver's P3a step (the lane
  text said `--phase=p3`; the determinism check reruns the exact failing
  invocation, which was `--phase=p3a`; `--phase=p3` would additionally chain
  p3b only after a p3a success, unreachable on the failure branch).
- p2-bin sha256 verified at launch: **c8fdf622dda2f3a79391b02986e324d412badf48ef9f7f7cad6d3dbb52227d33**
  (= fx11's recorded failing producer).
- Env: diagnosis_05/06 — `PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH`,
  `SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64`,
  `PYTHONUTF8=1`, `LC_ALL=C.UTF-8`.
- /d/wb state: HEAD **08dbcff71e5f**, `git status` clean — the same bytes the
  fx9/fx11 P3a compiled (1,833/1,833 in P2; P3a failed 02:58:03).
- Cache: `/d/wb/build/phased-selfhost/phase3-a/cache` preserved from the
  02:31 fx9/fx11 run (fx11 deliberately did NOT clean /d/wb); stage log
  `/d/wb/build/phased-selfhost/logs/stage3-a.log` restarted fresh by this run;
  progress log `/d/tmp/fx12/p3a.log`; driver log `/d/tmp/fx12/driver.log`.
- Stage log early shape: load_sources 2421/2421 (30.5s), SCV materialization
  active on the SAME snapshot identity as the failing run
  (`scv-revision-v2-c5eac84d…`).

## 3. Poll log (lane fx12, 03:15–04:36 KST)

Method: ~10-min cadence polls of the stage-log tail + `grep -c failed=0` +
first-error grep; driver aliveness via `ps -W`.

| KST | elapsed | state |
|---|---|---|
| 03:15:57 | 0 | driver launched; p2bin sha256 c8fdf622 verified; /d/wb HEAD 08dbcff71e5 clean |
| 03:22 | 6m | load_sources 2421/2421 (30.5s); SCV snapshot c5eac84d materialization active (same identity as the failing run); frontend-cache warm |
| 03:23 | 7m | [tldr-fallback] class-without-interface-hir events on snapshot path; 4 × failed=0 |
| 03:29 | 13m | frontend-cache hits=78 misses=34; [mir-slow] events only; 1,224 × failed=0 |
| 03:33 | 17m | unit-tldr import interface-hir on snapshot compiler sources |
| 03:39 | 23m | mir phase active (mir-slow dt 2–3s on driver/cache modules); 2,134 × failed=0 |
| 03:49 | 33m | hir round done=187/1790 cached=501 failed=0 — same shape as fx11's 02:39 poll (done=185 cached=260) |
| 03:58 | 42m | unit-tldr pass cycling on SCV snapshot path (same as fx11's 02:25 poll); 2,380 × failed=0 |
| 04:08 | 52m | mir-slow on cache/package modules; 2,642 × failed=0 |
| 04:18 | 1h02m | mir phase; no error at the original-failure-equivalent time |
| 04:26 | 1h10m | **PAST fx11's 1h07m46s failure point** — unit-tldr cycling on snapshot path, failed=0, no first-compile-error |
| 04:35 | 1h20m | fresh hir round done=127→128/1790 cached=429 failed=0 (mir round completed without the fx11 typecheck death); 3,313 × failed=0 |
| 04:36 | 1h21m | lane close: still clean; driver pid 1119 alive; rc pending |

## 4. Verdict — NOT REPRODUCED within the 1h21m observation window
(nondeterminism-leaning; final verdict awaits the detached run's rc)

The rerun — identical binary (c8fdf622), identical env, identical /d/wb
bytes, identical snapshot identity (scv-revision-v2-c5eac84d), warm preserved
cache — sailed **12+ minutes past the original failure point** (fx11 died
1h07m46s in, hir-shard first-error at hir round done=58/1790 cached 217→242,
E-OPTION-UNGUARDED-ASSIGN at representation_declarations_v1:356:33) and
completed the phase sequence that contained the death (hir 187 → unit-tldr
pass cycling → mir → **fresh hir round** done=128/1790) with **3,313 ×
failed=0 and zero first-compile-error events**. Failure is NOT deterministic
on the preserved-cache resume: it did not fire at the same point, in the same
round shape, with the same warm-cache state that produced it the first time.

This is strong evidence for the fx11 §3 "round/state-dependent" hypothesis:
the bogus typecheck is a stage-2-codegen-produced nondeterministic
mis-execution (per fx11 §4's stage-2-codegen reframing), not a deterministic
function of (binary, sources, env). CAUTION: it is not yet a clean "P3a
PASSES" either — the run had not reached rc by the lane close (04:36 KST) and
a later round could still fail; the detached driver (pid 1119,
/d/tmp/fx12/driver.log) keeps running and the next lane reads its rc:

- rc=0 → NONDETERMINISTIC confirmed: capture both logs' divergence (this
  doc's §3 vs fx11 §2) as the nondeterminism evidence; the next lane runs the
  fx7 §3 trace verdict on the new phase3-a/simple.exe (recipe branch 4).
- rc=1 with the SAME first error → the failure is deterministic on a
  different schedule; the landed instrumentation (§5) is the standing tool.
- rc=1 with a DIFFERENT first error → capture and diagnose (recipe branch 5).

## 5. Fix status / instrumentation landed (fx11 §5 step 2, executed)

Per the lane recipe, the E-OPTION-UNGUARDED-ASSIGN emitter was instrumented
fx9-style in `src/compiler/30.types/type_infer/inference_control.spl`
(`check_unguarded_option_assign_with_type`, the exact diagnostic site):

- `SIMPLE_OPT_GUARD_TRACE=1` + `SIMPLE_OPT_GUARD_TRACE_FILTER=<substring of
  the assignment span's file>` gate an `[opt-guard-trace]` eprint that fires
  only when the diagnostic path is reached, printing BOTH resolved sides:
  raw/resolved target kind (with the Named symbol id, its symbol-names-table
  membership — `NOT_IN_TABLE` is the prime suspect for an Option-typed target
  mis-read as non-optional — and the resolved name) and raw/resolved value
  kind with the unwrapped inner name. Default builds are silent (gate off);
  the trace is compiled in for the rebuild.
- fx9's stderr-flood lesson is honored structurally: the trace lives on the
  rare error-only path (the check already returns early on the hot path), so
  no throughput regression is expected — unlike the fx3 per-method-define
  prints.

REBUILD NOT LAUNCHED THIS LANE, deliberately: a fresh P2→P3a instrumented
rebuild writes the same `/d/wb/build/phased-selfhost/phase3-a` outputs as the
still-running determinism rerun and would destroy either its cache state or
its verdict. Next lane launches it only after the current run's rc is known
(driver pid 1119, /d/tmp/fx12/driver.log; recipe: fx9 driver's
`bootstrap-windows.sh --full-bootstrap --stop-after-stage2
--defer-stage2-compiler-tests --jobs=half --invalidate-cache=stage2` then
`build-phase3-phase4.shs --phase=p3a` with the diagnosis_05/06 env).

## 6. Landing

Landed this lane: (a) §2 identical-conditions rerun setup with sha256 proof;
(b) §3 full poll table 03:15–04:36 KST; (c) §4 the not-reproduced
verdict with the nondeterminism analysis and the three-way rc-conditional
follow-up; (d) §5 the landed fx9-style emitter instrumentation (env-gated,
span-file-filtered, error-path-only) + the deliberate no-rebuild rationale;
(e) append-only bug-db investigation-log entry 13 and rows 919/929 fx12
annotations, both `.sdn` manifests resealed (xxh3).

Bug `2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays
OPEN. Do NOT clean /d/wb (determinism rerun still live; phase3-a cache
preserved).
