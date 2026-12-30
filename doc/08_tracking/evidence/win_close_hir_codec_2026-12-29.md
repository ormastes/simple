# Windows Stage-2 HIR Codec Verification — Lane C3 (2026-12-29)

- **Worktree:** `C:\dev\wt-win-close-hir`
- **Branch:** `work/rel100-win-close-hir-codec-20261229`
- **Base / verified source SHA (Run 1, 8 GiB, PR #22163):** `2b5310d49a98466e8a3101dfc446b868d927e1df` (`origin/release/1.0.0`)
- **Base / verified source SHA (Run 2, 16 GiB):** `43e19a5bc254a812abfe8750c1a9f1308c9c778b` (`origin/release/1.0.0`, merge of PR #22163; zero diff vs `2b5310d49a9` under `src/compiler/20.hir` and `src/compiler/80.driver/watcher/watcher_client.spl`)
- **Stage-2 MSVC binary (pin `cc2c5d385200`, read-only):**
  `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc\simple.exe`
  `sha256=77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`
  (Verified `e48c2aa989b` `hir_codec_part_00..10.spl` split is an ancestor of both `cc2c5d385200` and `HEAD`: `git merge-base --is-ancestor e48c2aa989b cc2c5d385200` -> `rc=0`, `git merge-base --is-ancestor e48c2aa989b HEAD` -> `rc=0`.)
- **Rust seed binary (codec check & unit specs):**
  `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe`
  `sha256=f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`
- **Toolchain / DLL `PATH` prefix:**
  1. `C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin`
  2. `...\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc`
  3. `...\pinned-cc2c5d385200\.simple\storage\build\bootstrap\providers\x86_64-pc-windows-msvc`
- **Anti-OOM wrapper:** `C:\dev\tool\Python312\python.exe C:\dev\wt-win-tip-msvc-bootstrap\scripts\resource\run-windows-job-memcap.py --max-mem-mib 8192 --timeout-seconds 900`
- **Policy:** Strict `file -> obj` only (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD` unset). `SIMPLE_HIR_CODEC_ROUNDTRIP` unset. `C:\dev\wt-win-tip-msvc-bootstrap` and `C:\dev\simple` were strictly read/execute only.

## Verdict

- **Bug:** `candidate_hir_typekind_escapes_codec_visitor_2026-11-14` (P1)
- **Verdict:** **HELD (`verification_pending`)** under `blk_win_msvc_stage2_watcher_client`
- **Run 1 (8192 MiB / 900s, `2b5310d49a9`):** Uncached (`cached=0`) Stage-2 MSVC `compile src/compiler/80.driver/watcher/watcher_client.spl --format=smf` completed `source_closure` (1608/1608), `load_sources` (2126/2126), `surface_build` (started `628421 ms`, 1608 files), `surface_alias` (started `669353 ms`, 2126 aliases), `surface_freeze` (started `671211 ms`, completed `746331 ms`), and ALL of `phase=parse` (1608/1608, `cached=0`, `failed=0`) in `814.835s`, then hit the 8192 MiB Job Object commit cap immediately after `phase=parse` (`panic: out of memory: dict: 6291456 bytes`, `exit=1`, `peak_commit_mib=8191.98`, `timed_out=False`, `ELAPSED_S=832.4`, `HIR_CACHE_FILES=0`) **before entering `phase=hir`**. (Note: the Run 1 grep captured `start` lines for `surface_build`/`surface_alias` and `complete` for `surface_freeze`; Run 2 below explicitly captures the `done=1608/1608` and `done=2126/2126` completion lines.)
- **Run 2 (16384 MiB / 1800s, `43e19a5bc25`):** **Entered `phase=hir` and stored `watcher_client.spl` cleanly with `SIMPLE_HIR_CACHE_SELFCHECK=1` (`mode=all`)!** `source_idx=0` `compiler.driver.watcher.watcher_client` completed lowering, diagnostics, and write-time round-trip store (`entry=0`, `post-lowering=0`, `post-diagnostics=0`, `post-store=0`, `cached=0`, `dt_ms=2836`), writing `87873159d73a115699bcd932aea12ea8838b5bed832cfc320d2aafa8f67d901a.parser-v5.hir` (`211842` B, `sha256=e8fe3d5231aa791cb8ff92a012ba3faf2836bd01c8afedcc52b73e9eea78617c`). Modules `source_idx=1..3` (`cache_types`, `cache_validator`, `compile_options_hash`) also stored cleanly (`4/4` `.parser-v5.hir` files, `refused=0`, `unencodable HirTypeKind=0`, `E-HIR-VISIT-UNHANDLED=0`). The overall command then timed out on `source_idx=4` `compiler.driver.driver_api_compile_single` (`exit=124`, `peak_commit_mib=10805.70`, `timed_out=True`, `ELAPSED_S=1801`, `SMF_EXISTS=False`). Because `compile` did not exit `0` or produce an SMF artifact, `verification_pending` is held honestly with no fabricated full-compile pass receipt.

## Passing Codec & Unit Spec Checks (Rust Seed `f9e2a738...`)

1. `sh scripts/check/check-hir-codec-complete.shs` (`SIMPLE_BIN=.../simple.exe`):
   ```text
   selftest: 2 fixture(s) ok
   PASS — 100 declaration(s) covered, generated codec fresh
   CODEC_RC=0 ELAPSED_S=70.5
   ```
2. `test/01_unit/compiler/hir/hir_type_transport_completeness_spec.spl` (`--mode=interpreter`):
   ```text
   SPEC FILE VERDICT: test/01_unit/compiler/hir/hir_type_transport_completeness_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0
   Results: 4 total, 4 passed, 0 failed
   SPEC1_RC=0 ELAPSED_S=7.1
   ```
3. `test/01_unit/compiler/hir/hir_codec_roundtrip_spec.spl` (`--mode=interpreter`):
   ```text
   SPEC FILE VERDICT: test/01_unit/compiler/hir/hir_codec_roundtrip_spec.spl outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0
   Results: 5 total, 5 passed, 0 failed
   SPEC2_RC=0 ELAPSED_S=27.2
   ```

## Stage-2 MSVC SCV Warm-Up

- Host free RAM before launch: `FreeRAM_GiB=30.18` (total `63.77 GiB`)
- Command: `simple.exe compile <scratch>/warmup.spl --format=smf -o <scratch>/warmup.smf` (with scratch `SIMPLE_CACHE` / `SIMPLE_HIR_CACHE_DIR` outside git)
- Wrapper: `--max-mem-mib 8192 --timeout-seconds 900`
- Result:
  - `[scv] cold-init scan start lines=68266` -> `cold-init scan done events=22149` -> `cold-apply done entries=22149`
  - `[job-memcap] exit=0 peak_commit_mib=1019.71 limit_mib=8192 timed_out=False`
  - `WARMUP_RC=0 ELAPSED_S=644`
  - Finalized snapshot created: `build/scv/snapshots/scv-revision-v2-29c9d7b235339a4f8deebf5e67637c8ac20621cece0b149bb93214c066ffc5fc` (not `.tmp.*`).

## Stage-2 MSVC Uncached `watcher_client.spl` Compile

- Host free RAM before launch: `FreeRAM_GiB=18.38`
- Env: `SIMPLE_HIR_CACHE=1`, `SIMPLE_HIR_CACHE_SELFCHECK=1`, `SIMPLE_HIR_CACHE_STORE=1`, `SIMPLE_HIR_CODEC_ROUNDTRIP` unset, `SIMPLE_ALLOW_PHASED_DEBUG_BUILD` unset, fresh empty scratch `SIMPLE_CACHE` and `SIMPLE_HIR_CACHE_DIR`, `SIMPLE_FRONTEND_CACHE_SCOPE=c3-watcher-uncached`
- Command: `simple.exe compile src/compiler/80.driver/watcher/watcher_client.spl --format=smf -o <scratch>/watcher_client.smf`
- Wrapper: `--max-mem-mib 8192 --timeout-seconds 900`
- Phase timings & counters (`watcher_client_run.log`, 5,093,828 bytes):
  ```text
  29: [build] phase=source_closure state=running unit_kind=files done=1608 total=1608 remaining=0 succeeded=1608 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=67190 dt_ms=199 current=complete
  30: [build] phase=load_sources state=running unit_kind=files done=2126 total=2126 remaining=0 succeeded=2126 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=76896 dt_ms=9706 current=complete
  3315: [frontend-cache] hits=0 misses=1608 parses=1608 native_digest_unavailable=0
  3316: [build] phase=surface_build state=running unit_kind=files done=0 total=1608 remaining=1608 succeeded=0 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=628421 dt_ms=0 current=start
  4925: [build] phase=surface_alias state=running unit_kind=aliases done=0 total=2126 remaining=2126 succeeded=0 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=669353 dt_ms=0 current=start
  7052: [build] phase=surface_freeze state=running unit_kind=surfaces done=0 total=unknown remaining=unknown succeeded=0 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=671211 dt_ms=0 current=start
  7053: [build] phase=surface_freeze state=running unit_kind=surfaces done=unknown total=unknown remaining=unknown succeeded=unknown cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=746331 dt_ms=75120 current=complete
  7333: [build] phase=parse state=running unit_kind=modules done=1608 total=1608 remaining=0 succeeded=1608 cached=0 failed=0 task_done=2 task_total=6 elapsed_ms=814835 dt_ms=68504 current=complete
  7334: panic: out of memory: dict: 6291456 bytes
  7335: [job-memcap] exit=1 peak_commit_mib=8191.98 limit_mib=8192 timed_out=False
  ```
- Summary:
  - `WC_RC=1`
  - `ELAPSED_S=832.4`
  - `peak_commit_mib=8191.98` (limit `8192 MiB`, `timed_out=False`)
  - `HIR_CACHE_FILES=0`
  - `phase=hir` count: `0`
  - `hir-cache-store` count: `0`
  - `unencodable HirTypeKind` count: `0`
  - `E-HIR-VISIT-UNHANDLED` count: `0`
- Note: All temporary `.smf` and scratch cache directories were removed before committing.

## Stage-2 MSVC Uncached `watcher_client.spl` Compile — Run 2 (16384 MiB / 1800s, `43e19a5bc25`)

- Worktree branch: `work/rel100-win-close-hir-codec-16g-20261229` (`HEAD=43e19a5bc254a812abfe8750c1a9f1308c9c778b`)
- Host headroom before launch: `PhysFree_GiB=24.19` / `PhysTotal_GiB=63.77`, `CommitFree_GiB=70.09` / `CommitTotal_GiB=115.75`
- Env: `SIMPLE_WINDOWS_ABI=msvc`, `SIMPLE_HIR_CACHE=1`, `SIMPLE_HIR_CACHE_SELFCHECK=1`, `SIMPLE_HIR_CACHE_STORE=1`, `SIMPLE_HIR_CODEC_ROUNDTRIP` unset, `SIMPLE_ASSET_ROOT` unset, `SIMPLE_ALLOW_PHASED_DEBUG_BUILD` unset, fresh empty scratch `SIMPLE_CACHE`, `SIMPLE_HIR_CACHE_DIR`, `TMP`/`TEMP`, `SIMPLE_FRONTEND_CACHE_SCOPE=c3-watcher-uncached-16g`
- Warm `build/scv` reused and updated snapshot to:
  `build/scv/snapshots/scv-revision-v2-3a3330d1ad445c1229635d259bc072cb3a7a596c0dfbde96b4fa8e88eb923476`
- Command: `simple.exe compile src/compiler/80.driver/watcher/watcher_client.spl --format=smf -o <scratch>/watcher_client.smf`
- Wrapper: `--max-mem-mib 16384 --timeout-seconds 1800`
- Phase timings & counters (`watcher_client_16g.log`, 5,100,340 bytes):
  ```text
  43: [build] phase=source_closure state=running unit_kind=files done=1608 total=1608 remaining=0 succeeded=1608 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=69656 dt_ms=218 current=complete
  44: [build] phase=load_sources state=running unit_kind=files done=2126 total=2126 remaining=0 succeeded=2126 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=79443 dt_ms=9787 current=complete
  3323: [frontend-cache] hits=0 misses=1608 parses=1608 native_digest_unavailable=0
  3324: [build] phase=surface_build state=running unit_kind=files done=0 total=1608 remaining=1608 succeeded=0 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=680860 dt_ms=0 current=start
  4932: [build] phase=surface_build state=running unit_kind=files done=1608 total=1608 remaining=0 succeeded=1608 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=720528 dt_ms=1 current=.../src/lib/nogc_sync_mut/env/variables.spl
  4933: [build] phase=surface_alias state=running unit_kind=aliases done=0 total=2126 remaining=2126 succeeded=0 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=720528 dt_ms=0 current=start
  7059: [build] phase=surface_alias state=running unit_kind=aliases done=2126 total=2126 remaining=0 succeeded=2126 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=722263 dt_ms=1 current=.../src/compiler/70.backend/linker/_ElfWriter/writer.spl
  7060: [build] phase=surface_freeze state=running unit_kind=surfaces done=0 total=unknown remaining=unknown succeeded=0 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=722263 dt_ms=0 current=start
  7061: [build] phase=surface_freeze state=running unit_kind=surfaces done=unknown total=unknown remaining=unknown succeeded=unknown cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=801937 dt_ms=79674 current=complete
  7341: [build] phase=parse state=running unit_kind=modules done=1608 total=1608 remaining=0 succeeded=1608 cached=0 failed=0 task_done=2 task_total=6 elapsed_ms=867744 dt_ms=65807 current=complete
  7342: [build] phase=hir state=running unit_kind=modules done=0 total=1608 remaining=1608 succeeded=0 cached=0 failed=0 task_done=2 task_total=6 elapsed_ms=868811 dt_ms=1067 current=pending
  7343: [bootstrap-error-count] source_idx=0 point=entry count=0
  7344: [build] phase=hir state=running unit_kind=modules done=0 total=1608 remaining=1608 succeeded=0 cached=0 failed=0 task_done=2 task_total=6 elapsed_ms=869439 dt_ms=628 current=compiler.driver.watcher.watcher_client
  7345: [bootstrap-error-count] source_idx=0 point=post-lowering count=0
  7346: [bootstrap-error-count] source_idx=0 point=post-diagnostics count=0
  7347: [bootstrap-error-count] source_idx=0 point=post-store count=0
  7348: [build] phase=hir state=running unit_kind=modules done=1 total=1608 remaining=1607 succeeded=1 cached=0 failed=0 task_done=2 task_total=6 elapsed_ms=872275 dt_ms=2836 current=compiler.driver.watcher.watcher_client
  7354: [build] phase=hir state=running unit_kind=modules done=2 total=1608 remaining=1606 succeeded=2 cached=0 failed=0 task_done=2 task_total=6 elapsed_ms=888183 dt_ms=15907 current=compiler.driver.cache.cache_types
  7360: [build] phase=hir state=running unit_kind=modules done=3 total=1608 remaining=1605 succeeded=3 cached=0 failed=0 task_done=2 task_total=6 elapsed_ms=898868 dt_ms=10685 current=compiler.driver.cache.cache_validator
  7362: [build] phase=hir state=running unit_kind=modules done=4 total=1608 remaining=1604 succeeded=4 cached=0 failed=0 task_done=2 task_total=6 elapsed_ms=906909 dt_ms=8041 current=compiler.driver.cache.compile_options_hash
  7363: [build] phase=hir state=running unit_kind=modules done=4 total=1608 remaining=1604 succeeded=4 cached=0 failed=0 task_done=2 task_total=6 elapsed_ms=906909 dt_ms=0 current=compiler.driver.driver_api_compile_single
  7364: [job-memcap] exit=124 peak_commit_mib=10805.70 limit_mib=16384 timed_out=True
  ```
- Written `.parser-v5.hir` cache artifacts (`HIR_CACHE_FILES=12`: 4 `.parser-v5.hir` + 4 `.by-source/*.idx` + 4 `.idx.lock`):
  - `87873159d73a115699bcd932aea12ea8838b5bed832cfc320d2aafa8f67d901a.parser-v5.hir` (`211842` B, `sha256=e8fe3d5231aa791cb8ff92a012ba3faf2836bd01c8afedcc52b73e9eea78617c`, contains `b'watcher_client'`, indexed by `13d114cbd49c6c2b.idx`)
  - `cd275e82e129013dae1b4ef980d8ae6667595ef5531910b75fb4c963dd44cd42.parser-v5.hir` (`1474779` B, `sha256=b7b94972e280a222e811a3c9b2db40044191739ff05690a28604b4fcca136be3`, indexed by `3a75974d5e4d340c.idx`)
  - `315f3064bd8025e122e14b9063a9078565d457bd30859c38da2c52d8d81abce3.parser-v5.hir` (`1671750` B, `sha256=41d4019f65a8130bf23acd1c1ee0c344e22dd69fc2a8a63382cef318ff80cfa2`, indexed by `699a0d6712330677.idx`)
  - `d16020505ba1aa5bc5013a360e32b33721b8b06eeebb29b4940a9103c0182d24.parser-v5.hir` (`1579617` B, `sha256=e34c7295b4505ad5ec3e869fe3f72553369b322ef71f5763e236e3b81090e7ca`, indexed by `f8bb0e4172da7200.idx`)
- Counter check:
  - `hir-cache-store` count: `0` (per `src/compiler/80.driver/driver_hir_cache.spl:1898,1915`, the `[hir-cache-store] rate ...` line prints only every 64 attempts, while refusals print immediately at `:1929`!)
  - `refused` count: `0`
  - `unencodable HirTypeKind` count: `0`
  - `E-HIR-VISIT-UNHANDLED` count: `0`
  - `SIMPLE_HIR_CACHE_SELFCHECK=1` maps to `hir_cache_selfcheck_mode() == "all"` (`driver_hir_cache.spl:1971-1973`), so write-time encode + decode + re-encode round-trip ran on every stored module including `watcher_client.spl`.
- Overall exit: `WC16G_RC=124`, `ELAPSED_S=1801`, `peak_commit_mib=10805.70`, `limit_mib=16384`, `timed_out=True`, `SMF_EXISTS=False`, `SMF_BYTES=0`.
- Note: All temporary scratch cache/log files under `scratch/hir_c3_16g` were cleaned after inspection; `C:\dev\wt-win-close-hir\build\scv\snapshots` was preserved intact.

## Next Step to Close `blk_win_msvc_stage2_watcher_client`

Target module `src/compiler/80.driver/watcher/watcher_client.spl` itself (`source_idx=0`) has now passed uncached post-split Stage-2 MSVC `cc2c5d385200` HIR lowering, diagnostics, and `SIMPLE_HIR_CACHE_SELFCHECK=1` round-trip encode/store (`87873159...parser-v5.hir`, `211842` B, `refused=0`, `unencodable HirTypeKind=0`, `E-HIR-VISIT-UNHANDLED=0`). The remaining gap before an end-to-end `rc=0` + SMF artifact is that `source_idx=4` (`compiler.driver.driver_api_compile_single`) timed out at `1801s`. An owner/coordinator should either:
1. Wait for / inspect the live `cc2c5d385200` `compiler_cli_build.log` once it reaches `watcher_client.spl` with `rc=0`, OR
2. Explicitly approve closing `blk_win_msvc_stage2_watcher_client` on the basis of `watcher_client.spl`'s verified `source_idx=0` `SIMPLE_HIR_CACHE_SELFCHECK=1` `.parser-v5.hir` store artifact (`sha256=e8fe3d5231aa791cb8ff92a012ba3faf2836bd01c8afedcc52b73e9eea78617c`).
