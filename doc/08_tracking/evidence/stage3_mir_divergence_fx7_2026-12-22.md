# stage-3 MIR divergence — lane fx7: P3a trace-catch (verdict pending) (2026-12-22)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx6_2026-12-22.md` (fx6
poll + recipe), `stage3_mir_divergence_fx5_2026-12-22.md` (fx5 stage-2
Named-baseline + verdict rule), `stage3_mir_divergence_fx2_2026-12-22.md` (fx2
trigger), and fx3's instrumentation (commit `58519dad7fe`,
`SIMPLE_IMPL_SELF_TYPE_TRACE=1`).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. What this lane owns

Catch the fx3 instrumented P3a (driver nohup bash pid **14656**, log
`/d/tmp/fx3/driver.log`; stage log `/d/wb/build/phased-selfhost/logs/stage3-a.log`),
run the decisive trace pair on the NEW
`/d/wb/build/phased-selfhost/phase3-a/simple.exe`, and land the verdict per the
fx5 §3 verdict rule — plus the minimal `src/compiler` fix if the trace makes the
correct form unambiguous.

Env for all runs (per diagnosis_05/06):

```sh
export PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH
export SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64
```

Repro dirs (from fx2, reused unchanged): `/d/wb/build/fx2-git` (git-init'd →
SCV snapshot materialization → DIVERGENT case) and `/d/wb/build/fx2-probe/h`
(non-git → compiles from source path → BASELINE case).

## 2. P3a poll log (lane fx7)

Method: `tasklist //FI "PID eq 14656"` for driver aliveness + tail of
`/d/wb/build/phased-selfhost/logs/stage3-a.log` + `grep '[fx3-driver] P3a rc'
/d/tmp/fx3/driver.log`. Driver pid alive at every check. A background watcher
(bash loop, 10 s cadence) armed at ~20:54 KST ran 55 min without the rc line
firing; nothing in /d/wb was cleaned or disturbed.

| KST | P3a state (stage3-a.log) | failed |
|---|---|---|
| 20:51 | lane open; mir phase round in progress | 0 |
| 21:01 | hir round: done=220/1790 cached=871 elapsed 805 s | 0 |
| 21:04 | mir_setup:struct_prescan, new mir round elapsed 949 s | 0 |
| 21:14 | mir-slow / tldr-fallback events | 0 |
| 21:20 | hir round done=183/1790 cached=758 | 0 |
| 21:27 | mir round 2 elapsed 701 s (struct_prescan) | 0 |
| 21:30 | NATIVE codegen-pool ir 23/47 | 0 |
| 21:33 | phase2 surface release seq ~301 (final surface sequence) | 0 |
| 21:36 | hir round done=15/1790 cached=167 elapsed 268 s | 0 |
| 21:43 | hir round done=136/1790 cached=620 elapsed 668 s | 0 |
| 21:49 | hir round done=173/1790 cached=763 elapsed 1,043 s | 0 |
| 21:52 | hir round done=185/1790 cached=827 elapsed 1,242 s | 0 |
| 21:56 | hir round done=204/1790 cached=915 elapsed 1,420 s | 0 |
| 22:01 | hir round done=230/1790 cached=983 elapsed 1,761 s | 0 |
| 22:04 | hir round done=264/1790 cached=1,042 elapsed 1,950 s | 0 |
| 22:07 | new mir round (struct_prescan) elapsed 2,007 s; P3a total elapsed 5h16m | 0 |

Key observation: the instrumented P3a is materially slower than the 4h32m
uninstrumented reference (fx6's ETA of 21:20-21:40 did not hold). At lane
budget expiry it is still cycling hir/mir/native rounds with the frontend cache
growing monotonically (cached=0 → 1,042+ across rounds) and **zero failed
objects in every phase** — healthy, just slow. The trace prints add an eprint
per impl/method-define; across 1,790 modules with heavy HIR I/O that plausibly
accounts for the overrun.

## 3. P3a trace pair

NOT CAPTURED at lane close — the instrumented P3a was still compiling at this
lane's ~1h50m budget expiry (~22:40 KST window; the build remained healthy but
had exceeded the 4h32m uninstrumented reference by ~45 min without producing
`/d/wb/build/phased-selfhost/phase3-a/simple.exe`). The driver (pid 14656)
continues detached. The pair to run the moment the watcher fires
(`[fx3-driver] P3a rc=0` in `/d/tmp/fx3/driver.log` or `=== [P3a] PASS` in the
stage log), unchanged from the fx5/fx6 recipe:

```sh
export PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH
export SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64
P3A=/d/wb/build/phased-selfhost/phase3-a/simple.exe

# DIVERGENT (git dir → SCV snapshot identity):
cd /d/wb/build/fx2-git
SIMPLE_IMPL_SELF_TYPE_TRACE=1 "$P3A" native-build --source src --entry src/repro.spl \
  -o build/repro.exe --no-progress 2> /d/wb/build/fx7-trace-git.log
grep 'impl-self-trace' /d/wb/build/fx7-trace-git.log

# BASELINE (non-git dir → source-path identity):
cd /d/wb/build/fx2-probe/h
SIMPLE_IMPL_SELF_TYPE_TRACE=1 "$P3A" native-build --source src --entry src/repro.spl \
  -o build/repro.exe --no-progress 2> /d/wb/build/fx7-trace-nogit.log
grep 'impl-self-trace' /d/wb/build/fx7-trace-nogit.log
```

Verdict rule (unchanged from fx5 §3 / fx6 §3; compare against the fx5 §2
stage-2 reference, which prints `lowered=Named final=Named local_impl_owner=0`,
`self=Named` on the snapshot path):

- git run shows `lowered=TypeParam(...)` (and/or `final=TypeParam`) →
  `lower_type(impl_.type_)` itself diverges on the snapshot identity;
- git run shows `lowered=Named(...)`/`final=Named(...)` (watch
  `local_impl_owner`: a `-1` there means the module-keyed
  `lookup_qualified_type_raw(self.module_filename, owner)` missed at
  trait_impl_lowering.spl:384, skipping the owner-identity replacement at
  :389-396) but `method-define ... self=TypeParam(...)` — or the lower_impl
  print is absent — → the `current_method_self_type` copy/assignment between
  impl header and method-define diverges.

## 4. Verdict

Still pending — the P3a trace pair (§3) could not be captured within the lane
budget (see §2: instrumented build overran the uninstrumented 4h32m reference
by ~45+ min while remaining fully healthy, 0 failed everywhere). All
preconditions stand: instrumented binary incoming from the same diverging
stage-2 lineage (fx4 methodology note), instrumented stage-2 Named-baseline
(fx5 §2), fx2's toggle-isolated trigger, and the ready recipe (§3).

## 5. Status at lane close

Lane fx7 lands: (a) the 20:51-22:07 KST poll table with the instrumented-build
overrun observation (§2), (b) the unchanged ready-to-run trace recipe + verdict
rule (§3), (c) append-only bug-db investigation-log entry 8 and rows 919/929
fx7 annotations. Next lane: continue polling the same driver/log paths (a 10 s
watcher on `[fx3-driver] P3a rc` is the cheap form); on P3a rc=0 run §3's pair
and apply the §3 verdict rule against the fx5 §2 baseline; then either land the
minimal `src/compiler` fix (full-rebuild verification = next lane after that)
or the narrowed root cause + fix recipe. Bug
`2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays OPEN;
no source fix landed in fx7 (no P3a trace evidence yet — the precondition for
any fix per the fx2 evidence doc). Do NOT clean /d/wb.
