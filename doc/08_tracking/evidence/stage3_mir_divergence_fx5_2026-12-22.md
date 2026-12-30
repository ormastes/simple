# stage-3 MIR divergence — lane fx5: trace pair + verdict (2026-12-22)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx4_2026-12-22.md` (fx4
poll + recipe), `stage3_mir_divergence_fx2_2026-12-22.md` (fx2 trigger), and
fx3's instrumentation (commit `58519dad7fe`, `SIMPLE_IMPL_SELF_TYPE_TRACE=1`,
prints in `src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl`
~line 396 and `declaration_lowering.spl` ~line 124).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. What this lane owns

Catch the fx3 instrumented P3a (driver nohup bash pid **14656**, log
`/d/tmp/fx3/driver.log`; stage log `/d/wb/build/phased-selfhost/logs/stage3-a.log`),
run the decisive trace pair on the NEW
`/d/wb/build/phased-selfhost/phase3-a/simple.exe`, and land the verdict:
`lower_type(impl_.type_)` divergence vs `current_method_self_type`
copy/assignment divergence.

Env for all runs (per diagnosis_05/06):

```sh
export PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH
export SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64
```

Repro dirs (from fx2, reused unchanged): `/d/wb/build/fx2-git` (git-init'd →
SCV snapshot materialization → DIVERGENT case) and `/d/wb/build/fx2-probe/h`
(non-git → compiles from source path → BASELINE case).

## 2. Instrumented stage-2 reference (executed while P3a compiled)

Binary: `/d/wb/build/bootstrap/pinned-src/pinned-58519dad7fe8/.simple/storage/build/bootstrap/stage2/x86_64-pc-windows-gnu/simple.exe`
(the fx3 P2 rebuild of the instrumented `58519dad7fe` source; `--version` =
`Simple v1.0.0-rc.1`). Full stderr traces:
`/d/wb/build/fx5-trace-s2-git.log` (git dir), `/d/wb/build/fx5-trace-s2-nogit.log`.

**Git dir (SCV snapshot path), stage-2 — the correct-behavior reference:**

```
[impl-self-trace] lower_impl module=D:/wb/build/fx2-git/build/scv/snapshots/scv-revision-v2-8046433349ea1bcdc77ea184ca4a57dbbc22f04cf80e729385c0834abbee9ba1/src/repro.spl owner=Sock local_impl_owner=0 lowered=Named(id=0) final=Named(id=0)
[impl-self-trace] method-define module=D:/wb/build/fx2-git/build/scv/snapshots/scv-revision-v2-8046433349ea1bcdc77ea184ca4a57dbbc22f04cf80e729385c0834abbee9ba1/src/repro.spl fn=is_valid self=Named(id=0)
[impl-self-trace] method-define module=D:/wb/build/fx2-git/build/scv/snapshots/scv-revision-v2-8046433349ea1bcdc77ea184ca4a57dbbc22f04cf80e729385c0834abbee9ba1/src/repro.spl fn=set_fd self=Named(id=0)
```

`[mir] 1/1 PASS`; rc=1 only at the final native link (scratch repo has no
`src/runtime/runtime.c` — environmental, post-MIR, as in fx1/fx2). So the
stage-2-executed impl-header path types `self` `Named` even on the snapshot
path identity — confirming fx2's "S2 lowers the same snapshot clean".

Non-git dir on the stage-2 binary aborts early at
`SCV-E-ADMISSION: source-inventory-root-not-git` (single stderr line, rc=1) —
the stage-2 build treats non-admission as fatal rather than falling back to
the source tree. That is a stage-2-vs-stage-3 behavioral difference in itself,
but the git-dir trace above is the reference the verdict rule needs. (fx2's
non-git PASS observation was on the old P3a binary, which does fall back.)

## 3. P3a trace pair

Not yet captured at lane budget expiry — P3a was still compiling (see §5).
The pair to run the moment the watcher fires (`[fx3-driver] P3a rc=0` in
`/d/tmp/fx3/driver.log` or `=== [P3a] PASS` in the stage log), unchanged from
the fx4 recipe except for the output log names:

```sh
export PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH
export SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64
P3A=/d/wb/build/phased-selfhost/phase3-a/simple.exe

# DIVERGENT (git dir → SCV snapshot identity):
cd /d/wb/build/fx2-git
SIMPLE_IMPL_SELF_TYPE_TRACE=1 "$P3A" native-build --source src --entry src/repro.spl \
  -o build/repro.exe --no-progress 2> /d/wb/build/fx5-trace-git.log
grep 'impl-self-trace' /d/wb/build/fx5-trace-git.log

# BASELINE (non-git dir → source-path identity):
cd /d/wb/build/fx2-probe/h
SIMPLE_IMPL_SELF_TYPE_TRACE=1 "$P3A" native-build --source src --entry src/repro.spl \
  -o build/repro.exe --no-progress 2> /d/wb/build/fx5-trace-nogit.log
grep 'impl-self-trace' /d/wb/build/fx5-trace-nogit.log
```

Verdict rule (compare against the §2 stage-2 reference, which prints
`lowered=Named final=Named local_impl_owner=0`, `self=Named` on the snapshot
path):

- git run shows `lowered=TypeParam(...)` (and/or `final=TypeParam`) →
  `lower_type(impl_.type_)` itself diverges on the snapshot identity;
- git run shows `lowered=Named(...)`/`final=Named(...)` (watch
  `local_impl_owner`: a `-1` there means the module-keyed
  `lookup_qualified_type_raw(self.module_filename, owner)` missed, skipping
  the owner-identity replacement at trait_impl_lowering.spl:389-396) but
  `method-define ... self=TypeParam(...)` — or the lower_impl print is absent —
  → the `current_method_self_type` copy/assignment between impl header and
  method-define diverges.

## 4. Verdict

Pending the §3 trace pair (P3a unfinished at lane budget expiry).

## 5. Status at lane budget expiry

Lane budget (~1 h 50 m from ~17:20 KST) expired ~19:05 KST with P3a still
compiling; the detached driver (pid 14656) continues; nothing in /d/wb was
cleaned or disturbed. This lane therefore lands: (a) the instrumented stage-2
Named-baseline trace (§2 — new evidence), (b) the poll log below, (c) the
ready-to-run trace recipe + verdict rule (§3-4) for the next lane.

Poll log (lane fx5; method: `tasklist //FI "PID eq 14656"` for driver aliveness
+ tail of `/d/wb/build/phased-selfhost/logs/stage3-a.log`; driver pid alive at
every check):

| KST | P3a state (stage3-a.log) | failed |
|---|---|---|
| 17:20 | hir 73/1790 (cached=155); native_staged batch-1 48/1790 earlier | 0 |
| 17:34 | hir 83/1790 (cached=178) | 0 |
| 17:38 | mir 1024/1790 (elapsed 5.3 min of mir phase) | 0 |
| 17:43 | native_compile batch 5/16 begun | 0 |
| 17:48 | hir 213/1790 (cached=262); log actively written (mir-slow dt=11.4 s on hir_lowering.types) | 0 |
| 17:58 | frontend-cache hits=65/28 misses (324 parses) | 0 |
| 18:03 | mir 352/1790 | 0 |
| ~19:05 | still compiling at budget expiry (no `[fx3-driver] P3a rc` line) | 0 |

(Phase counters restart per phase/batch, so `done=` figures are not monotone
across rows; every `failed=` counter in the log stayed 0 throughout.)

Next lane (trace-catch): continue polling the same driver/log paths; on P3a
rc=0 run §3's pair and apply the §3 verdict rule against the §2 baseline;
append the trace + verdict to this doc, the bug db (append-only), and rows
919/929; then either land a minimal source fix (verifying with `bin/simple
check` on touched files, noting seed-parse caveats) or hand the narrowed root
cause + fix recipe to the fix lane. Bug
`2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays OPEN;
no source fix landed in fx5 (no P3a trace evidence yet — the precondition for
any fix per the fx2 evidence doc).
