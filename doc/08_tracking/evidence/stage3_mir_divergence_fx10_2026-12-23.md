# stage-3 MIR divergence — lane fx10: fresh P2→P3a build watch (verdict pending, P3a compiling at lane close) (2026-12-23)

Extends `doc/08_tracking/evidence/stage3_mir_divergence_fx9_2026-12-23.md` (fx9:
measured cutover, filter-gated trace, fresh detached P2→P3a launch)
← fx8 ← fx7 ← fx5 ← fx4 ← fx2 (trigger).
Bug record: `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`.

## 1. Lane mandate

Watch the fx9 detached driver (pid **4476**,
`bash p2_p3a_driver.sh`; log `/d/tmp/fx9/driver.log`, P2 transcript
`/d/tmp/fx9/p2.log`, P3a transcript `/d/tmp/fx9/p3a.log`, stage log
`/d/wb/build/phased-selfhost/logs/stage3-a.log`) through P2 and into P3a.
P2 is the compile-verification of fx9's trace-filter edit (1,833 modules;
fails fast if malformed). Expected: P2 rc=0 ~01:50 KST, P3a ~4.5 h at
uninstrumented speed, binary ~05:40–06:00 KST. Land progress at the lane
close; parent lands PRs. Do NOT clean /d/wb. If the P3a binary appears
within the window, run the staged trace `/d/tmp/fx3/fx7-trace.sh` (exports
`SIMPLE_IMPL_SELF_TYPE_TRACE=1` + `SIMPLE_IMPL_SELF_TYPE_TRACE_FILTER=repro`)
from `/d/wb/build/fx2-git` against
`/d/wb/build/phased-selfhost/phase3-a/simple.exe` and land the verdict per
fx7 §3 / fx9 §5, plus the matching fx8 §5 minimal fix if unambiguous.

## 2. Build-watch poll log (lane fx10, 00:47–CLOSE KST)

Method: ~15-min cadence polls of `grep '[fx9-driver]' /d/tmp/fx9/driver.log`
+ P2/P3a transcript tails; driver aliveness via
`powershell Get-CimInstance Win32_Process` (pid 4476). Zero `error` lines in
`/d/tmp/fx9/p2.log` throughout.

| KST | state |
|---|---|
| 00:47 | lane open: driver started 00:41:12 KST, HEAD=08dbcff71e5 (fx9 filter-gated trace commit); P2 in `Building Rust seed compiler + runtime library` |
| 00:58 | rust seed build FINISHED `Finished bootstrap profile in 9m 39s`, `native_process_status=0 shell_status=0`; 0 error lines in p2.log; driver pid 4476 confirmed alive |
| 01:05 | P2 progressing: `event=step name=cargo-build-or-skip elapsed_s=1139`, bootstrap authority freezing `libspl_hosted_runtime.rlib`, junction into bootstrap generations; driver pid 4476 alive (tasklist) |
| 01:11 | bootstrap-preflight.log live (01:11:13); transient cargo/rustc children; p2.log step-buffered |
| 01:19 | phase1 snapshot preserved (`phase1-snapshot-preserve elapsed_s=7`); Stage 3 file workers starting (RSS cap ~19.9 GB); 0 error lines in p2.log |
| 01:28 | stage-2 native build in progress: `simple` pid 6492 running since 01:13:31 (5,113 s CPU, multi-core), `stage2-native-build.log` live (01:26:08); `failed=0` ×1 in p2.log, none >0 |
| 01:34 | **stage-2 compile-verification PASSED**: `Cache: reused 0 modules; rebuilt 1833` (all modules rebuilt from source with the fx9 filter-gated trace edit, zero failures), `Stage 2: running bootstrap compiler sanity` — fx9's edit compiles clean across the full 1,833-module tree |
| 01:41 | sanity done; `Stage 2: proving struct receiver/runtime capability` — native metadata probes `shell-status=0` |
| 01:49:14 | **P2 rc=0** (68 min, matches ~70-min reference); `VERDICT — DEFERRED: stage=stage2 exit=0` (compiler-test matrix deferred per `--defer-stage2-compiler-tests`, marker written) |
| 01:50:17 | **P3a started** by driver; `p2bin=/d/wb/build/bootstrap/pinned-src/pinned-08dbcff71e5f/.simple/storage/build/bootstrap/stage3/x86_64-pc-windows-gnu/stage2-admitted/simple.exe` — the find matched the JUST-REBUILT 08dbcff71e5 stage2-admitted binary (correct lineage: instrumented-by-source P3a produced by the current source's stage-2) |
| 01:55 | P3a in SCV decode (`decode progress=20000/21922`); build-mode=file, threads=12, link=one-binary, spy=1 |

| 01:57 | lane-close sample: P2 verdict lines + P3a banner confirmed in driver/p3a logs (`Building Stage 3 (file mode, link=one-binary, spy=1, threads=12) -> /d/wb/build/phased-selfhost/phase3-a/simple.exe`); **landing decision: land P2-verified + P3a-compiling progress; the trace-catch moves to the next lane** |
| 02:02 | post-landing sample: P3a `phase=load_sources done=2421/2421 remaining=0 succeeded=2421 cached=0 failed=0` (stage3-a.log) — hir/mir rounds next |

## 3. Trace verdict

STILL PENDING — the P3a binary does not exist yet at lane close (`/d/wb/build/phased-selfhost/phase3-a/simple.exe` not linked; P3a started 01:50:17 KST with a ~4.5 h ETA → ~05:40–06:00 KST, exactly as fx9 projected for an uninstrumented-speed build). All preconditions stand: filter-gated instrumented P3a incoming (built from the just-rebuilt pinned-08dbcff71e5 stage-2), fx5 Named-baseline, fx2 toggle-isolated trigger, staged verified script (`/d/tmp/fx3/fx7-trace.sh`, exports `TRACE=1 FILTER=repro`). Next lane on `[fx9-driver] P3a rc=0`: run the trace pair from `/d/wb/build/fx2-git` (divergent) against the new binary and land the verdict per fx7 §3, then the matching fx8 §5 minimal fix.

## 4. Landing

Landed this lane: (a) §2 build-watch poll table 00:47–01:57 KST with the **P2 rc=0 verdict (01:49:14, ~68 min, 1,833/1,833 modules rebuilt, 0 failed) — fx9's filter-gated trace edit is compile-verified**, and the P3a-start observation (correct stage2-admitted binary lineage); (b) unchanged verdict playbook (§3); (c) append-only bug-db investigation-log entry 11 and rows 919/929 fx10 annotations, both `.sdn` manifests resealed (xxh3); (d) this evidence doc.

Bug `2026-12-22_stage3_mir_erased_generic_record_identity_divergence` stays OPEN; no source fix landed in fx10 (no P3a trace evidence yet — the precondition for any fix per the fx2 evidence doc). Do NOT clean /d/wb. The fx9 driver (pid 4476) remains detached and alive; next lane continues polling `grep '[fx9-driver] P3a rc' /d/tmp/fx9/driver.log`.
