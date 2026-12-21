# Windows x86_64 self-hosted bootstrap run 2 — 2026-12-22 (lane wb2)

Host: DESKTOP-5A4V03J, Windows 10 (Git Bash MINGW64), 12 CPUs, 32 GB RAM.
Source: `origin/release/1.0.0` @ `0c4426e055c05df080939de9aaf6add161afaaa9`.
Lane: hero lane wb2 (continuation of wb-a, whose 2026-12-21 evidence and
next-run recipe live in `doc/08_tracking/evidence/win_bootstrap_2026-12-21/`).
Branch: `work/wb2-20261222`. PR opened by this lane; merge by parent.

## Verdict

**P1 (Rust seed) complete + frozen (generation `e9020e31...`, sha256
`6478babf...`); P2 stage-2 native self-host compile 1832/1832 modules, 0 failed
(two independent full compiles), stage-2 binary linked (99,325,440 bytes,
sha256 `5adc779e...`) and ADMITTED** — `stage2-admitted/admission.env`
(`schema=simple-bootstrap-stage2-admission-v2`, `status=admitted`,
sanity + receiver evidence SHA-256 recorded). This clears the exact gate that
blocked wb-a on 2026-12-21 (diagnosis_02's sanity-link stage is where the
`\\?\` defect bit; at the D:/wb short root the sanity link and all admission
sub-steps passed). **P3a/P3b/P4 not reached** (lane budget; P3a was not
started — the run carried `--stop-after-stage2`). Rows 862/919/929 get
progress notes only; none of their awaited closure receipts exist yet.

## Timeline (all times Asia/Seoul)

| Time | Event |
|---|---|
| 03:15 | preflight: found D:/wb `.simple/storage` caches from 2026-12-21 gone (diagnosis_04); synced /d/wb to tip 0c4426e055c (reset --hard after removing copy-broken `.spipe` symlinks; 119 tracked files restored via `git checkout-index -a -f`) |
| 03:20 | run 1: `bootstrap-windows.sh --full-bootstrap --stop-after-stage2 --defer-stage2-compiler-tests --jobs=half` |
| 03:21-03:45 | P1 seed built + frozen, generation `a6d6ac8a...-afa29ebc...` (cargo 1187 s) |
| 03:55-04:08 | P2 compile 1832/1832 modules, 0 failed |
| 04:11 | P2 link FAILED: `lld: error: unable to find library -lunwind` (diagnosis_05); VERDICT ABORTED stage=stage2 |
| 04:22 | run 2: identical command + `SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64` (admission-required env per `admit-stage2-toolchain-env.shs:72`) |
| 04:22-04:43 | P1 re-frozen under new fingerprint (CC changed): generation `e9020e31...-bae90453...`, seed sha256 `6478babf...` (cargo 947 s, warm cache) |
| 04:44 | stage2-native-cache identity abort: `changed: producer_sha256,inputs_sha256` (old cache from run-1 seed) |
| 04:47 | run 3: same env + `--invalidate-cache=stage2` |
| 04:47-04:54 | P1 cache hit (fingerprint match, no cargo rebuild); prior attempt evicted per lineage policy |
| 04:54-05:07 | P2 stage-2 recompile (1832 modules; `Cache: reused 0 modules; rebuilt 1832.`) + link with llvm-mingw clang (no -lunwind error) |
| 05:08-05:28 | Stage 2 sanity admission (frontend-bootstrap-0 / scv-prime → receiver sub-steps); outer log wrapper killed 05:14 by session harness timeout but the detached script tree survived and ran to completion |
| 05:28 | **Stage 2 ADMITTED** — `stage2-admitted/admission.env` `status=admitted`, candidate sha256 `5adc779e...`; runtime capsule sealed |

## Receipts

- `receipt_digests.txt` — seed/stage-2 SHA-256, generations, timings, log paths.
- `diagnosis_04_lost_wb_caches.md` — D:/wb `.simple/storage` caches missing at
  start; full rebuild required; seal step moot.
- `diagnosis_05_lunwind_link.md` — stage-2 link `unable to find library
  -lunwind`: MSYS2 CLANG64 llvm package ships no `clang.exe`, so the link
  resolved to the static-only `C:/llvm/install` clang; the 12-21 run worked
  because its session carried `D:/dev/simple-toolchains/llvm-mingw-.../bin` on
  PATH / `CC`. Fixed by setting `SIMPLE_LLVM_MINGW_ROOT` per the lane's own
  documented override; side effect: new P1 fingerprint → stage2 cache
  identity abort → `--invalidate-cache=stage2`.
- Run transcripts (on-host, not committed): `/d/tmp/wb2/p2_run.log` (run 1),
  `p2_run2.log` (run 2), `p2_run3.log` (run 3).
- Live artifacts retained on-host (not committed): pinned checkout
  `/d/wb/build/bootstrap/pinned-src/pinned-0c4426e055c0` with
  `.simple/storage/build/bootstrap` (seed generation, stage2 cache, attempt
  transcripts).

## Prior-run diagnoses still applicable

- diagnosis_01 (2026-12-21): MSYS2 CLANG64 llvm 23.1.8 provides the shared
  libLLVM for the GNU lane — still installed and admitted (`warning: LLVM
  23.1.8 admitted by major 23`).
- diagnosis_02 (2026-12-21): `\\?\` long-path defect in
  `windows_process_request_valid_v1` — avoided again by the short root D:/wb
  (no stream path approached 247 chars; run-1 stage2 compile emitted and
  consumed `\\?\`-prefixed object paths without hitting the owned-spawn
  rejector).
- diagnosis_03 (2026-12-21): cache-seal reuse path moot — no prior caches
  existed to seal (diagnosis_04); run 3's `--invalidate-cache=stage2` eviction
  was handled by the lineage policy automatically.

## Next run (if P2 admitted but P3a not reached)

1. From `/d/wb`, keep `SIMPLE_LLVM_MINGW_ROOT=/d/dev/simple-toolchains/llvm-mingw-20260922-ucrt-x86_64` exported (required by `admit-stage2-toolchain-env.shs`; also fixes the -lunwind link driver).
2. `sh scripts/bootstrap/build-phase3-phase4.shs --phase=p3 --p2-bin=<admitted stage2 simple.exe> --win-config=mingw`.
3. Do NOT clean D:/wb between runs — the stage2-native-cache and frozen seed generation are valid only under the run-2 fingerprint env.
