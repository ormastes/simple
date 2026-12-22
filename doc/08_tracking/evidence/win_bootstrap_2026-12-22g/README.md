# Windows x86_64 self-hosted bootstrap run 8 — 2026-12-22 (lane wb8)

Host: DESKTOP-5A4V03J, Windows 10 (Git Bash MINGW64), 12 CPUs, 32 GB RAM.
Source: `origin/release/1.0.0` @ `81a00fccbfd` (merged PR #19518, wb7 evidence;
`/d/wb` untouched — phase3-a/phase3-b caches retained and reused; admitted
stage-2 binary preserved under
`/d/wb/build/bootstrap/pinned-src/pinned-0c4426e055c0/`).
Lane: P3b -> P4a -> P4b watch lane wb8 (continuation of wb7; prior evidence in
`doc/08_tracking/evidence/win_bootstrap_2026-12-22f/` (wb7, P3a PASS caught)
back through `win_bootstrap_2026-12-22/` (wb2)).
Branch `work/wb8-20261222`. PR opened by this lane; merge by parent.

Run environment (unchanged from wb3-wb7):

- `SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64` (wb2 diagnosis_05)
- `PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH` (wb3 diagnosis_06)
- Same detached invocation as wb4-wb7: attempt 4 launched 08:40 KST (nohup pid 1808 by lane wb4), wrapper transcript `/d/tmp/wb4/p4_run.log`, stage logs `/d/wb/build/phased-selfhost/logs/stage3-*.log`.

## Verdict

**P3b FAILED ~13:41 KST (29 min after its 13:11:52 start) — first-error unit
`owner=0/4@0` died in MIR shard sealing (`sealed_failed=24`), ledger
publication stayed incomplete, and the file-worker pool reported aggregate
failure `exit=1 failed_modules=1749; link blocked`.** The wrapper transcript
never printed a `[P3b] FAIL` banner; wrapper pid 1808 exited with the build's
exit=1 (dead by 13:49 poll, zero `simple.exe` processes). P4a/P4b never
started; deploy + live post-deploy acceptance not reached.

Root cause (full analysis `diagnosis_09_p3b_mir_erased_generic_record_identity.md`):
**stage-3 compiler self-host divergence.** P3b is the P3a binary recompiling
the byte-identical SCV snapshot that the stage-2 producer compiled with **0
MIR errors and 0 failed objects** for P3a (stage3-a.log grep-verified). The
P3a binary's MIR lowering rejects erased-generic record field access —
`field '<f>' on erased generic value '<T>': no record identity could be
inferred at this call site` — 67 errors across 7 files
(`cancellation.spl` 22, `tcp_socket.spl` 14, `observation_v4.spl` 8,
`task.spl` 5, `sffi/io.spl` 4, `external_text.spl` 4, `process_ops.spl` 1).
The in-run unit-tldr/interface-hir retry path hit the same class again
(mirerr 12→67 across polls) — deterministic, NOT the wb4 diagnosis_07
transient llc cascade (zero tool-probe events, calm host). **No attempt-5
restart made** (same producer + same tree would reproduce; needs a compiler
fix first). Not todo:1302-related (aarch64 HIR-memory class; G-P4A-DYN-SPY-SANITY
never reached).

`doc/10_metrics/bootstrap/windows_p4_binary_receipt.txt` NOT produced;
todo 929 stays **open** (verification_pending); todo 919 stays
**verification_pending** (P3a PASS received, P3b now FAILS on a stage-3
defect); todo 931 untouched; row 862 untouched.

## Key timings (Asia/Seoul)

| Milestone | Time |
|---|---|
| P3a PASS (attempt 4, per wb7 receipt) | 13:11:52 |
| P3b start (same detached invocation) | 13:11:52 |
| first MIR shard errors (owner 0/4@0) | ~13:27 |
| aggregate failure, wrapper exit | ~13:41:34 (log mtime) |
| wb8 lane: confirmed dead, evidence captured | 13:49–13:55 |

## Per-stage state at evidence capture (~13:55 KST)

- **P3a: PASS** (wb7 receipt; binary sha256 `9361e103...51e0`).
- **P3b: FAIL** — diagnosis_09; fail snapshot digests in `receipt_digests.txt`.
- **P4a / P4b: not reached** (depend on P3b binary; invocation exited).
- Deploy to `bin/release/x86_64-pc-windows-gnu/` and the
  `windows_release_1_0_0_native_verification_acceptance_spec.spl` live
  acceptance: not reached.

## Poll timeline (lane wb8; consolidated `/d/tmp/wb8/poll_all.log`)

| Time | state | notes |
|---|---|---|
| 13:30 | stage3-b 9,288 lines, phase=parse round 2 after owner 0/4@0 BLOCKED | mirerr 12, failed 0 |
| 13:40 | phase=hir done=115/1789 cached=131 | mirerr 67, failed 0, blocked 2 |
| 13:49 | log final: aggregate failure exit=1 failed_modules=1749; pid 1808 dead | **P3b FAIL** |

`grep -c 'native-compile-failed'` on the P3b log relevant windows = 0; the
failure is MIR-seal + ledger-publication, not native codegen. Zero
`llc not found|tool-probe` events (contrast diagnosis_07).

## Continuity notes

1. Do NOT clean `/d/wb` — phase3-a binary + caches stay; a fixed stage-3
   compiler must first be rebuilt (new P3a) before P3b can be retried.
2. PATH requirement (diagnosis_06) and `SIMPLE_LLVM_MINGW_ROOT`
   (diagnosis_05) remain in force.
3. Next lane: file/land the stage-3 MIR lowering bug from diagnosis_09, then
   re-run `scripts/bootstrap/build-phase3-phase4.shs --phase=p3` from `/d/wb`
   and watch for `=== [P3b] PASS`, then the P4a gate
   `=== [P4a] PASS (G-P4A-DYN-SPY-SANITY) ===`, then P4b.
4. P3a binary evidence (unchanged, wb7): sha256
   `9361e10339891ba3173dca1e2b228486688a2a12adb9e693c3f56ac967b251e0`,
   `Simple v1.0.0-rc.1`, hello gate PASS.
