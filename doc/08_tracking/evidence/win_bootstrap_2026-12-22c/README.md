# Windows x86_64 self-hosted bootstrap run 4 — 2026-12-22 (lane wb4)

Host: DESKTOP-5A4V03J, Windows 10 (Git Bash MINGW64), 12 CPUs, 32 GB RAM.
Source: `origin/release/1.0.0` @ `88e8eba31d9` (same tip as lane wb3;
`/d/wb` untouched — phase3-a object/HIR caches retained and reused; admitted
stage-2 binary preserved under
`/d/wb/build/bootstrap/pinned-src/pinned-0c4426e055c0/`).
Lane: poller/continuation lane wb4 (continuation of wb3; prior evidence in
`doc/08_tracking/evidence/win_bootstrap_2026-12-22b/` and
`doc/08_tracking/evidence/win_bootstrap_2026-12-22/`). Branch
`work/wb4-20261222`. PR opened by this lane; merge by parent.

## Verdict

**P3a attempt 3 (wb3's surviving run, pid 21016) FAILED at ~08:26 KST in the
native_compile phase after 2.5 h of healthy HIR-phase progress** — a
transient host-load cascade: 16/16 consecutive `llc --version` tool-probe
spawns failed inside a resource-pressure window (sibling workers
simultaneously crashed with 0xC0000142 STATUS_DLL_INIT_FAILED), the
in-memory probe cache classified `llc` as broken for the rest of the
process, and all 1271 remaining modules failed with `llc not found`. Fully
diagnosed: `diagnosis_07_native_compile_tool_probe_cascade.md`. Post-failure
verification shows both `llc.exe` (MSYS2 clang64, LLVM 23.1.8) and
`clang.exe` (llvm-mingw, 23.1.2) answer `--version` immediately — no
toolchain defect, no source fix required.

**Recovery (ONE permitted restart, attempt 4):** re-launched the identical
`--phase=p3` command detached at ~08:40 KST (nohup, pid 1808,
transcript `/d/tmp/wb4/p4_run.log`); the probe cache is in-memory only so a
fresh producer re-probes, and the phase3-a HIR/object cache
(`cached=458` at failure time) makes re-invocation cheap. Attempt 4 was
alive and past the P3a banner at lane budget expiry; the next lane polls
`/d/wb/build/phased-selfhost/logs/stage3-a.log` (fresh attempt-4 log
content appended to the same file; the PASS line is
`=== [P3a] PASS (...) ===`, after which P3b starts automatically because
the invocation is `--phase=p3`).

## Poll timeline — attempt 3 (all times Asia/Seoul, source: `/d/wb/build/phased-selfhost/logs/stage3-a.log`)

| Time | phase | done (fresh) | cached | total progressed | failed | producer alive |
|---|---|---|---|---|---|---|
| 07:51 | hir | 109 | 383 | 492/1789 | 0 | yes (pid 21016) |
| 07:56 | hir | 119 | 386 | 505/1789 | 0 | yes |
| 08:06 | hir | 181 | 437 | 618/1789 | 0 | yes |
| 08:11 | hir | 205 | 458 | 663/1789 | 0 | yes |
| 08:16 | native_compile (new) | 0/24 | 0 | — | 0 | yes |
| 08:20 | native_compile | 2/24 | 0 | — | 0 | yes |
| 08:26 | native_compile | — | — | — | 1271 | **FAIL, exited** |

Healthy rate through 08:11: ~2.6–11 objects/min (done+cached, accelerating
as the HIR cache filled). Failure confined to the native_compile phase,
which begins the per-unit `llc`/`clang` tool spawns.

## Continuity notes

1. Do NOT clean `/d/wb` — attempt 4 reuses the phase3-a HIR/object cache;
   the failing native_compile units re-run with a fresh probe cache.
2. PATH requirement from diagnosis_06 stays in force for any bootstrap
   command on this host:
   `PATH=/c/msys64/clang64/bin:/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64/bin:$PATH`
   plus `SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64`.
3. If attempt 4 hits the same `llc not found` cascade while the host is
   calm, treat as a REAL bug in the tool-probe retry policy (16 consecutive
   transient misses with no backoff/recovery hook) and file against
   `src/compiler/95.interp/interpreter/llvm/tools.spl`.

## Receipts

- `diagnosis_07_native_compile_tool_probe_cascade.md` — exact error lines,
  probe-cache mechanism, post-failure tool verification, restart rationale.
- `receipt_digests.txt` — poll snapshots, log/tool hashes.
- Live transcripts (on-host, not committed): `/d/tmp/wb4/poll.log`,
  `/d/tmp/wb4/p4_run.log` (attempt 4),
  `/d/tmp/wb4/stage3-a.log.fail-snapshot`.
- Live build log (on-host, not committed):
  `/d/wb/build/phased-selfhost/logs/stage3-a.log` (attempts 3+4).
- ICE receipt from attempt 3:
  `/d/wb/build/ice/21016_n803562791511457780/ice_receipt.tsv`.
- Live build tree (on-host, not committed): `/d/wb/build/phased-selfhost/`
  (phase3-a cache/objects — safe to reuse; do NOT clean).
