# Windows x86_64 self-hosted bootstrap run 7 — 2026-12-22 (lane wb7)

Host: DESKTOP-5A4V03J, Windows 10 (Git Bash MINGW64), 12 CPUs, 32 GB RAM.
Source: `origin/release/1.0.0` @ `b9e7b13b478` (merged PR #19451, wb6 evidence;
`/d/wb` untouched — phase3-a HIR/object caches retained and reused; admitted
stage-2 binary preserved under
`/d/wb/build/bootstrap/pinned-src/pinned-0c4426e055c0/`).
Lane: catch-the-PASS / continuation lane wb7 (continuation of wb6; prior
evidence in `doc/08_tracking/evidence/win_bootstrap_2026-12-22e/` (wb6 poll,
healthy-in-progress) back through `win_bootstrap_2026-12-22/` (wb2)).
Branch `work/wb7-20261222`. PR opened by this lane; merge by parent.

Run environment (unchanged from wb3–wb6):

- `SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64` (wb2 diagnosis_05)
- `PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH` (wb3 diagnosis_06)
- Build command: `scripts/bootstrap/build-phase3-phase4.shs --phase=p3 ...` (stage2-admitted producer), detached attempt 4 started 08:40 KST (nohup pid 1808 by lane wb4), wrapper transcript `/d/tmp/wb4/p4_run.log`, stage log `/d/wb/build/phased-selfhost/logs/stage3-a.log`.

## Verdict

**P3a attempt 4 PASS — 13:11:52 KST (4h32m into the run), 0 failed objects in
every phase round and zero llc/clang tool-probe events across the whole run**
(diagnosis_07 cascade never recurred; no restart, no diagnosis_08). The
cumulative HIR cache watermark completed **1789/1789**; the producer then ran
mir → native_compile → native_staged, linked
`/d/wb/build/phased-selfhost/phase3-a/simple.exe` (**130,050,560 bytes**, mtime
13:00:16), compiled the Hello gate (`hello.exe`, 204,288 bytes, mtime 13:11)
with the fresh P3a binary, and printed:

```
=== [P3a] PASS (/d/wb/build/phased-selfhost/phase3-a/simple.exe) ===
```

Live checks at 13:17 KST (lane-run, not just gate): P3a binary
`--version` → `Simple v1.0.0-rc.1`, rc=0; `hello.exe` → `hello`, rc=0.

**P3b started automatically 13:11:52** (same detached invocation; marker
`=== [P3b] Building Stage 3 (file mode, link=one-binary, spy=1, threads=6) -> /d/wb/build/phased-selfhost/phase3-b/simple.exe ===`, log `/d/wb/build/phased-selfhost/logs/stage3-b.log`, fresh `phase3-b/cache/hir` ledger, 1789-module closure re-queued). At lane budget expiry (13:20 KST) P3b is **compile-in-progress and healthy** (SCV decode 21904 events, closure selected=1789, 4 file-workers, 0 failures). P3b is a full second-stage compile with the ~20x-slower-than-seed P3a producer, so P4a/P4b + deploy + live post-deploy acceptance are **not reached** this lane.

`doc/10_metrics/bootstrap/windows_p4_binary_receipt.txt` NOT produced;
todo 929 stays **open** (verification_pending) — closure requires the P4 binary
+ live post-deploy check receipts. todo 919 stays **verification_pending**
(P3a PASS received, P3b→P4 chain still in flight). todo 931 untouched (no P4
binary, no full sweep). Row 862 untouched (no XRay trace-edge/backend-DLL
evidence).

## Key timings (attempt 4, Asia/Seoul)

| Milestone | Time |
|---|---|
| attempt 4 launch (nohup pid 1808, wb4) | 08:40 |
| P3a binary linked (130,050,560 B) | 13:00:16 |
| Hello gate compiled + run | 13:11 |
| **P3a PASS** | **13:11:52** |
| P3b start | 13:11:52 |
| wb7 lane budget expiry | ~13:20 |

## Per-stage state at lane budget expiry (~13:20 KST)

- **P3a: PASS** (evidence above; digests in `receipt_digests.txt`).
- **P3b: in progress, healthy** — stage3-b.log 257 lines, hir ledger initialized, 0 failed.
- **P4a / P4b: not reached** (depend on P3b binary).
- Deploy to `bin/release/x86_64-pc-windows-gnu/` and the
  `windows_release_1_0_0_native_verification_acceptance_spec.spl` live
  acceptance: not reached.

## Poll timeline (lane wb7, snapshots: `/d/tmp/wb7/poll_*.log`; consolidated `poll_all.log` in this dir)

| Time | state | notes |
|---|---|---|
| 11:44 | hir 1669/1789, round done=415 cached=1399 failed=0 | lane start |
| 11:49 | hir 1671, mir-slow events | 0 failed |
| 11:54 | hir 1672 | 0 failed |
| 12:08 | hir 1689 (new group round) | 0 failed |
| 12:13 | hir 1736 | 0 failed |
| 12:28 | hir 1789/1789 complete | 0 failed |
| 12:37 | phase=mir, struct_prescan (silent ~9 min, workers burning CPU: pid 16492/16796 ~2366s CPU each) | 0 failed |
| 12:47 | mir-slow modules progressing | 0 failed |
| 12:57 | phase=native_compile (16-module group, task 5/6) | 0 failed |
| 13:01 | phase=native_staged (batch-1/2 done=48) | 0 failed |
| 13:08 | P3a binary linked 13:00:16; Hello gate compiling (pid 18212, `--threads 1` first-run compile) | — |
| 13:13 | hello.exe exists (13:11) | — |
| 13:12–13:16 | `=== [P3a] PASS ===` 13:11:52 in `/d/tmp/wb4/p4_run.log`; stage3-b.log appears (P3b) | **P3a PASS** |

`grep -c 'native-compile-failed'` on the full attempt-4 stage3-a.log = 0 at
every poll; `grep -ciE 'llc not found|tool-probe'` = 0.

## Continuity notes

1. Do NOT clean `/d/wb` — P3b reuses the phase3-a cache lineage and writes phase3-b under `/d/wb/build/phased-selfhost/phase3-b/`.
2. PATH requirement from diagnosis_06 and `SIMPLE_LLVM_MINGW_ROOT` from diagnosis_05 stay in force for any bootstrap command on this host.
3. The `--phase=p3` invocation continues automatically: P3b (now) → P4a (`=== [P4a] PASS (G-P4A-DYN-SPY-SANITY) ===`) → P4b (`=== [P4b] PASS ===`). Wrapper transcript `/d/tmp/wb4/p4_run.log`; per-stage logs `/d/wb/build/phased-selfhost/logs/stage3-*.log`.
4. P3a binary evidence for the next lane: sha256
   `9361e10339891ba3173dca1e2b228486688a2a12adb9e693c3f56ac967b251e0`,
   `Simple v1.0.0-rc.1`, hello gate PASS.
