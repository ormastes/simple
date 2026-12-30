# stage-3 MIR divergence — lane fx6: P3a trace-catch (2026-12-22)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx5_2026-12-22.md` (fx5
stage-2 Named-baseline trace + verdict rule), `stage3_mir_divergence_fx2_2026-12-22.md`
(fx2 trigger), and fx3's instrumentation (commit `58519dad7fe`,
`SIMPLE_IMPL_SELF_TYPE_TRACE=1`).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. What this lane owns

Catch the fx3 instrumented P3a (driver nohup bash pid **14656**, log
`/d/tmp/fx3/driver.log`; stage log `/d/wb/build/phased-selfhost/logs/stage3-a.log`),
run the decisive trace pair on the NEW
`/d/wb/build/phased-selfhost/phase3-a/simple.exe`, and land the verdict per the
fx5 §3 verdict rule.

Env for all runs (per diagnosis_05/06):

```sh
export PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH
export SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64
```

Repro dirs (from fx2, reused unchanged): `/d/wb/build/fx2-git` (git-init'd →
SCV snapshot materialization → DIVERGENT case) and `/d/wb/build/fx2-probe/h`
(non-git → compiles from source path → BASELINE case).

## 2. P3a poll log (lane fx6)

Method: `tasklist //FI "PID eq 14656"` for driver aliveness + tail of
`/d/wb/build/phased-selfhost/logs/stage3-a.log` + `grep '[fx3-driver] P3a rc'
/d/tmp/fx3/driver.log`. Driver pid alive at every check.

| KST | P3a state (stage3-a.log) | failed |
|---|---|---|
| 19:14 | mir-slow events (exact_extern_provenance, provider_globals) | 0 |
| 19:19 | mir-slow (mir_cfg_select, mir_target_hir_asm_guard) | 0 |
| 19:24 | (tail mir-slow; `failed=0`) | 0 |
| 19:29 | mir-shard done owner=0/2@0+fork-m8 64/64 sealed_failed=0; hir-residency refused file-worker-unit | 0 |
| 19:34 | mir-slow (function_lowering dt=21.99s; generic_struct_spec_v1 4.1s) | 0 |
| 19:38 | mir-slow (expr_dispatch dt=126.5s) | 0 |
| 19:43 | phase2 surface release seq=1287-1289 (linker/_ElfWriter) | 0 |
| 19:48 | native_compile batch-1 0/48 begun (elapsed 1,400,502 ms) | 0 |
| 19:53 | native_cache 0/16 → hir 45/1790 (cached=202) | 0 |
| 19:58 | hir 126/1790 (cached=428) | 0 |
| 20:03 | (watcher check; phases cycling) | 0 |
| 20:07 | mir full phase 156/1790 (11.5 min into mir phase) | 0 |
| 20:12 | native_compile 3/48 | 0 |
| 20:17 | hir 25/1790 (cached=142), next batch round | 0 |
| 20:22 | native_compile 4/16 (deferred_body) | 0 |
| 20:27 | hir 108/1790 (cached=430) | 0 |
| 20:32 | mir struct_prescan setup (new mir round) | 0 |
| 20:37 | native_compile 2/16 (fiber_scheduler) | 0 |
| 20:42 | hir 133/1790 (cached=376) | 0 |
| 20:44 | mir 390/1790 (363s into mir phase) | 0 |

## 3. P3a trace pair

NOT CAPTURED at lane close — P3a was still compiling at this lane's ~1h50m
budget expiry (started 16:51:41 KST after P2 rc=0 16:51:12; the previous
uninstrumented P3a took 4h32m, so a ~21:20-21:40 KST finish was the realistic
window). The driver (pid 14656) continues detached; nothing in /d/wb was
cleaned or disturbed. The pair to run the moment the watcher fires
(`[fx3-driver] P3a rc=0` in `/d/tmp/fx3/driver.log` or `=== [P3a] PASS` in the
stage log), unchanged from the fx5 recipe except for the output log names:

```sh
export PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH
export SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64
P3A=/d/wb/build/phased-selfhost/phase3-a/simple.exe

# DIVERGENT (git dir → SCV snapshot identity):
cd /d/wb/build/fx2-git
SIMPLE_IMPL_SELF_TYPE_TRACE=1 "$P3A" native-build --source src --entry src/repro.spl \
  -o build/repro.exe --no-progress 2> /d/wb/build/fx6-trace-git.log
grep 'impl-self-trace' /d/wb/build/fx6-trace-git.log

# BASELINE (non-git dir → source-path identity):
cd /d/wb/build/fx2-probe/h
SIMPLE_IMPL_SELF_TYPE_TRACE=1 "$P3A" native-build --source src --entry src/repro.spl \
  -o build/repro.exe --no-progress 2> /d/wb/build/fx6-trace-nogit.log
grep 'impl-self-trace' /d/wb/build/fx6-trace-nogit.log
```

Verdict rule (unchanged from fx5 §3; compare against the fx5 §2 stage-2
reference, which prints `lowered=Named final=Named local_impl_owner=0`,
`self=Named` on the snapshot path):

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

Still pending — the P3a trace pair (§3) could not be captured within the lane
budget. All preconditions stand: instrumented binary (compiled by the same
diverging stage-2 lineage, per fx4's methodology note), instrumented stage-2
Named-baseline (fx5 §2), fx2's toggle-isolated trigger, and the ready recipe.

## 5. Status at lane close

Lane fx6 budget (~1h50m from ~19:05 KST) expired ~20:55 KST with P3a still
compiling (driver pid 14656 alive, `failed=0` in every phase throughout).
This lane lands: (a) the 19:14-20:42 KST poll table (§2), (b) the unchanged
ready-to-run trace recipe + verdict rule (§3), (c) append-only bug-db
investigation-log entry 7 and rows 919/929 fx6 annotations. Next lane:
continue polling the same driver/log paths (one watcher cycle already armed);
on P3a rc=0 run §3's pair and apply the §3 verdict rule against the fx5 §2
baseline; then either land the minimal `src/compiler` fix (full-rebuild
verification = fx7) or the narrowed root cause + fix recipe. Bug
`2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays OPEN;
no source fix landed in fx6 (no P3a trace evidence yet — the precondition for
any fix per the fx2 evidence doc). Do NOT clean /d/wb.
