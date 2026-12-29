# Windows Stage-2 HIR Codec Verification — Lane C3 (2026-12-29)

- **Worktree:** `C:\dev\wt-win-close-hir`
- **Branch:** `work/rel100-win-close-hir-codec-20261229`
- **Base / verified source SHA:** `2b5310d49a98466e8a3101dfc446b868d927e1df` (`origin/release/1.0.0`)
- **Stage-2 MSVC binary (pin `cc2c5d385200`, read-only):**
  `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc\simple.exe`
  `sha256=77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`
  (Verified `e48c2aa989b` `hir_codec_part_00..10.spl` split is an ancestor of `HEAD`: `rc=0`.)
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
- **Reason:** Uncached (`cached=0`) Stage-2 MSVC `compile src/compiler/80.driver/watcher/watcher_client.spl --format=smf` completed `source_closure` (1608/1608), `load_sources` (2126/2126), `surface_build`, `surface_alias`, `surface_freeze`, and ALL of `phase=parse` (1608/1608, `cached=0`, `failed=0`) in `814.835s`, then hit the 8192 MiB Job Object commit cap immediately after `phase=parse` (`panic: out of memory: dict: 6291456 bytes`, `exit=1`, `peak_commit_mib=8191.98`, `timed_out=False`, `ELAPSED_S=832.4`, `HIR_CACHE_FILES=0`) **before entering `phase=hir`**. Zero `hir-cache-store`, zero `unencodable HirTypeKind`, and zero `E-HIR-VISIT-UNHANDLED` lines were emitted because `phase=hir` was never reached.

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

## Next Step to Close `blk_win_msvc_stage2_watcher_client`

Re-running uncached single-process `compile src/compiler/80.driver/watcher/watcher_client.spl --format=smf` under Stage-2 MSVC requires **> 8192 MiB commit cap** (e.g., `16384 MiB` on a host with sufficient free RAM) and **timeout > 900s** (e.g., `1800s`), since parsing the 1608-module closure alone took `814.8s` and hit `8191.98 MiB` before `phase=hir` started; alternatively, wait for the live `cc2c5d385200` `compiler_cli_build` campaign log to reach and encode `watcher_client.spl`.
