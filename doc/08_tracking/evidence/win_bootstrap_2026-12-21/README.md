# Windows x86_64 self-hosted bootstrap attempt — 2026-12-21 (lane wb-a)

Host: DESKTOP-5A4V03J, Windows 10 (Git Bash MINGW64), 12 CPUs, 32 GB RAM.
Source: `origin/release/1.0.0` @ `11b7b533d0efd658940947af47ab9dfb62100328`.
Lane: hero lane wb-a; branch `work/wb-a-20261221`. Not merged by this lane.

## Verdict

**Furthest stage reached: P1 (Rust seed) complete + frozen; P2 compile complete
(1832/1832 modules, 0 failed) with the stage-2 binary linked; P2 sanity
admission blocked by a precisely-diagnosed Windows path-length defect; P3a/3b/4
not reached.** Two real defects and one environment gap were diagnosed with
receipts (see `diagnosis_*.md`):

1. `diagnosis_01_llvm_prefix.md` — the Windows GNU lane needs a MinGW LLVM
   prefix with shared `libLLVM-$V.dll` + `libLLVM-$V.dll.a`; the ambient static
   LLVM 23.1.0 prefix failed admission. **Fixed on-host**: installed MSYS2
   CLANG64 `mingw-w64-clang-x86_64-llvm` 23.1.8 (admitted, major 23).
2. `diagnosis_02_runtime_cc_path_length.md` — **product defect**: at the Stage 2
   sanity link, `host_path_native`→`_host_long_path` prefixes `\\?\` on any
   stream path >247 chars, and `windows_process_request_valid_v1` rejects the
   `\\?\` form, failing the owned `runtime-cc` spawn closed. Checkout roots
   deeper than ~31 chars hit this (stderr `+.err` was 250 chars at wb-a).
   Worked around with a short root (`D:/wb`, 215/219 chars).
3. `diagnosis_03_cache_seal.md` — relocated bootstrap caches lose the read-only
   "sealed" attributes `bootstrap-cache-lineage.shs` requires when archiving a
   prior attempt (and sealing everything breaks the active tree). Reuse path
   documented for the follow-up run.

## Timeline (all times Asia/Seoul)

| Time | Event |
|---|---|
| 18:37 | toolchain inventory recorded (`toolchain_inventory.md`) |
| 18:44 | run 1 (deep worktree wb-a): abort at LLVM admission (diagnosis 01) |
| 19:12 | pacman install MSYS2 CLANG64 llvm 23.1.8 |
| 19:51 | run 2 (wb-a): P1 seed built+frozen (~18 min, `8d3b0b09...`); P2 compiled 1832/1832; sanity link failed (diagnosis 02) |
| 19:51-20:29 | runs from short root D:/wb (marker reset; cache seal; see diagnosis 03); P1 re-frozen (`f9cf6db7...`) |
| 20:38 | receipts consolidated; budget exhausted before P2 admission rerun |

## Receipts

- `toolchain_inventory.md` — full on-host toolchain versions.
- `receipt_digests.txt` — seed/stage-2 SHA-256, seed stamp, timings.
- `p2_build.log` / `p2_timing.env` — run 2 full transcript (P1+P2 compile).
- `p2_build_retry3.log` / `p2_timing_retry3.env` — short-root P1 re-freeze.
- `diagnosis_01_llvm_prefix.md`, `diagnosis_02_runtime_cc_path_length.md`,
  `diagnosis_03_cache_seal.md` — exact commands, exit codes, log lines,
  root-cause analysis with source citations.
- Live artifacts retained on-host (not committed): deep run stage-2 rejected
  binary `simple.exe.rejected` (sha256 `1be8a906...`), seed generations under
  both pinned checkouts, `D:/wb` short-root checkout with copied caches.

## Next run (expected ~25 min to P2 admission on D:/wb)

1. Seal read-only ONLY the prior-attempt cache dirs
   (`.simple/storage/build/bootstrap/stage3/**/stage2-native-cache` and other
   `*.prior-attempt-*` dirs), never the live storage tree.
2. `cd /d/wb && sh scripts/bootstrap/bootstrap-windows.sh --full-bootstrap
   --stop-after-stage2 --defer-stage2-compiler-tests --jobs=half`
3. Then P3a: `sh scripts/bootstrap/build-phase3-phase4.shs --phase=p3
   --p2-bin=<admitted stage2> --win-config=mingw` from `/d/wb`.
