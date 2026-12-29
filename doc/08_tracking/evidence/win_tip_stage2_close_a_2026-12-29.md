# Windows Tip Stage-2 Verification Batch A (2026-12-29)

- **Worktree:** `C:\dev\wt-win-vtip-a`
- **Branch:** `work/rel100-win-tip-stage2-close-a-20261229`
- **Verified source SHA:** `1030c5fad36ab65fcbbaeab7bf1b3465c2ba4110` (base `origin/release/1.0.0`)
- **Stage-2 MSVC binary (pin `cc2c5d385200`, read-only):**
  `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc\simple.exe`
  `sha256=77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`
  (Verified ancestors of `cc2c5d385200`: `ea2b636e318` COFF debug-section skip in `smf_group_object_adapter.spl`, `e48c2aa989b` `hir_codec_part_00..10.spl` split.)
- **Rust seed binary (interpreter specs & codec completeness):**
  `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe`
  `sha256=f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`
- **Toolchain / PATH prefix:**
  1. `C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin`
  2. `...\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc`
  3. `...\pinned-cc2c5d385200\.simple\storage\build\bootstrap\providers\x86_64-pc-windows-msvc`
- **Anti-OOM wrapper:** `C:\dev\tool\Python312\python.exe C:\dev\wt-win-tip-msvc-bootstrap\scripts\resource\run-windows-job-memcap.py`
- **Policy:** Strict `file -> obj` only (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD` unset). `C:\dev\wt-win-tip-msvc-bootstrap` remained strictly untouched (read/execute only).

## Summary Table

| # | Bug ID | Verdict | Summary |
|---|--------|---------|---------|
| 1 | `windows_stage_runnable_pe_admission_2026-11-07` | **HELD (`verification_pending`)** | Live `check-stage-binaries-runnable.shs --verbose` against temp-staged `cc2c5d385200` Stage-2 MSVC `simple.exe` PASSED (`--version rc=0`, `compile rc=0`, `native-build rc=0`, `selftest 15/15`, 54s; `executed_count=18 = 15 selftest fixtures + 3 live invocations`). Both specs PASS (`1/1` + `4/4`). Temp staging removed immediately. Held per PR #22079 Carbon review (P1) pending post-`ea2b636e318` GNU PE (`x86_64-pc-windows-gnu`, `todo:919`) live scan. |
| 2 | `candidate_hir_typekind_escapes_codec_visitor_2026-11-14` | **HELD (`verification_pending`)** | `check-hir-codec-complete.shs` (seed) PASS (`100 decls fresh`, 40s), both HIR specs PASS (`4/4` + `5/5`). Uncached Stage-2 `compile watcher_client.spl --format=smf` under 8192 MiB / 300s timed out (`rc=124`, `peak_commit_mib=3057.75 MiB`) in `phase=parse 972/1606` before entering `phase=hir`. Held under `blk_win_msvc_stage2_watcher_client`. |
| 3 | `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` | **HELD (`verification_pending`)** | LLVM 23.1.1 C selfcheck PASS (`0 failure(s)`, `rc=0`, 2s), both unit specs PASS (`2/2` + `3/3`). `native_build_phased_pools_admitted_v1` (`src/app/cli/native_build_output_plan.spl:200-217`) unconditionally returns `false`, making `native_build_main.spl:5229` (`native_build_route: hir_workers=<n> verdict=admitted`) permanently unreachable under `file -> obj`-only policy. Held honestly; never confused `[file-worker]` with `hir-shard`. |

## Bug 1: `windows_stage_runnable_pe_admission_2026-11-07` — HELD (`verification_pending`)

- Timestamp: `2026-12-29T08:45:19Z` .. `2026-12-29T08:47:02Z`
- Provenance: Executed Stage-2 MSVC `simple.exe` (`sha256=77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`) was built from `cc2c5d38520034e0fee7d4f773ace4c02a3cf185`, while the guard script checkout is `1030c5fad36ab65fcbbaeab7bf1b3465c2ba4110` (`git diff cc2c5d385200..1030c5fad36 -- scripts/check/check-stage-binaries-runnable.shs src/compiler/80.driver/smf_group_object_adapter.spl` is empty).
- Receipt `win_vtip_a_20261229_stage_live`: `executed_count=18` = **15 selftest fixtures + 3 live invocations**.
- Temporary staging: copied `cc2c5d385200` Stage-2 `simple.exe` to `bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe`, ran `git add -f` (index-only), ran guard, then immediately ran `git rm --cached -f -r -- bootstrap/` and `rm -rf bootstrap/` (`bootstrap exists: NO`).
- Command: `SIMPLE_WINDOWS_ABI=msvc sh scripts/check/check-stage-binaries-runnable.shs --verbose`
  ```text
  check-stage-binaries-runnable: selftest 15/15 fixtures correct
  check-stage-binaries-runnable: scanning C:/dev/wt-win-vtip-a (rev=<working tree>)
  check-stage-binaries-runnable: probing bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe
  check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe --version -> rc=0 (ok)
  check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe compile -> rc=0 (ok)
  check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe native-build -> rc=0 (ok)
  PASS — 3 invocation(s) executed across 1 binary(ies), 0 crashes
  LIVE_RC=0 ELAPSED_S=54
  ```
- Specs (Rust seed `f9e2a738...`, `--mode=interpreter`, short `TMP=$WT/.tmp_spec_b1`, removed afterwards):
  - `test/01_unit/scripts/windows_stage_runnable_pe_repro_spec.spl`: `outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`, 36s; also verified `passes check-stage-binaries-runnable.shs --selftest (15 fixtures)`)
  - `test/01_unit/scripts/stage_binary_platform_format_prevention_spec.spl`: `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`, 10s)
- Verdict (updated per PR #22079 Carbon review P1): **HELD as `verification_pending`** under `blk_w4_stage_pe_binaries`. The COFF debug/discardable section skip fix (`ea2b636e318`) passed live scanning on the MSVC x86_64 Stage-2 PE (`77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`). Confirmed no post-`ea2b636e318` GNU Stage-2 `simple.exe` (`x86_64-pc-windows-gnu`) exists under `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap`; GNU PE live scan (`todo:919`) remains pending.

## Bug 2: `candidate_hir_typekind_escapes_codec_visitor_2026-11-14` — HELD (`verification_pending`)

- Post-split codec check: `hir_codec_part_00..10.spl` present (`e48c2aa989b` is an ancestor of `cc2c5d385200` and `HEAD`).
- `check-hir-codec-complete.shs`:
  - Attempt 1 (Stage-2 `cc2c5d385200` wrapped with `--max-mem-mib 4096 --timeout-seconds 240`): timed out during cold SCV init (`[scv] cold-apply done entries=22147`, `[job-memcap] exit=124 peak_commit_mib=821.59 limit_mib=4096 timed_out=True`, 241s, `rc=2`).
  - Attempt 2 (`SIMPLE_BIN=.../simple.exe` Rust seed `f9e2a738...`):
    ```text
    selftest: 2 fixture(s) ok
    PASS — 100 declaration(s) covered, generated codec fresh
    SEED_CODEC_RC=0
    ```
    (40s)
- Specs (Rust seed `f9e2a738...`, `--mode=interpreter`):
  - `test/01_unit/compiler/hir/hir_type_transport_completeness_spec.spl`: `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`, 5s)
  - `test/01_unit/compiler/hir/hir_codec_roundtrip_spec.spl`: `outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`, 20s)
- Uncached (`cached=0`) Stage-2 `watcher_client.spl` HIR encode attempts (`--max-mem-mib 8192 --timeout-seconds 300`, empty `SIMPLE_HIR_CACHE_DIR`, `SIMPLE_FRONTEND_CACHE_SCOPE=b2-uncached-probe`, `SIMPLE_HIR_CACHE=1`, `SIMPLE_HIR_CACHE_SELFCHECK=1`, `SIMPLE_HIR_CACHE_STORE=1`, `compile src/compiler/80.driver/watcher/watcher_client.spl --format=smf --target=x86_64-pc-windows-msvc`):
  - Run 1 (`2026-12-29T08:47:39Z` .. `08:52:39Z`, cold SCV): `COMPILE_RC=124`, `ELAPSED_S=300`, `peak_commit_mib=780.00 MiB`, `CACHE_FILES=0` (completed `cold-apply done entries=22147`, timed out before writing snapshot).
  - Run 2 (`2026-12-29T08:53:16Z` .. `08:58:17Z`, SCV inventory warm, snapshot build): `COMPILE_RC=124`, `ELAPSED_S=301`, `peak_commit_mib=838.45 MiB`, `CACHE_FILES=0` (completed snapshot `scv-revision-v2-10bfea41bb21407b8eb5d7f4c65e93b30e259ff3791544999a57ba7535939d08`, reached `source_closure done=1152/1417` in 31.7s).
  - Run 3 (`2026-12-29T08:58:31Z` .. `09:03:32Z`, warm SCV snapshot, `SIMPLE_HIR_CODEC_ROUNDTRIP` unset to avoid double round-trip while retaining `SIMPLE_HIR_CACHE_SELFCHECK=1`): `COMPILE_RC=124`, `ELAPSED_S=301`, `peak_commit_mib=3057.75 MiB`, `CACHE_FILES=0` (completed `source_closure` of 1606 files in 46.8s, reached `phase=parse done=972/1606` at `elapsed_ms=291204`, timed out before entering `phase=hir`).
- Read-only check of in-progress `cc2c5d385200` `stage2-compiler-tests/.../compiler_cli_build.log` (2,808,121 bytes, last write `2026-12-29T09:02:35Z`):
  - Two `[hir-cache-store] rate attempts=64 stored=64 refused=0 io_failed=0` lines; zero `unencodable HirTypeKind` or `E-HIR-VISIT-UNHANDLED` hits so far.
  - `watcher_client.spl` has not yet been lowered/encoded in that log.
- Verdict: HELD honestly as `verification_pending` under `blk_win_msvc_stage2_watcher_client`. Once the live `cc2c5d385200` `compiler_cli_build.log` completes `watcher_client.spl` HIR store (or a longer timeout cap is allowed), re-check for zero `unencodable HirTypeKind` / `E-HIR-VISIT-UNHANDLED` and close.

## Bug 3: `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` — HELD (`verification_pending`)

- Timestamp: `2026-12-29T08:46:22Z` .. `2026-12-29T08:46:33Z`
- Win32 POv4 C selfcheck (`clang.exe -std=c11 -O1 -I src/runtime src/runtime/test/runtime_process_observation_v4_win32_selfcheck.c src/runtime/runtime_process_owned.c -o <scratch>/pov4_selfcheck.exe -ladvapi32 -lkernel32 -luser32 -lpsapi`):
  - `CLANG_RC=0` (3 CRT deprecation warnings on `getenv`/`sscanf` only)
  - `PASS: 0 failure(s)`
  - `POV4_SELFCHECK_RUN_RC=0`, `ELAPSED_S=2` (scratch exe removed immediately)
- Specs (Rust seed `f9e2a738...`, `--mode=interpreter`):
  - `test/01_unit/runtime/win32_process_observation_v4_reproducer_spec.spl`: `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`, 5s)
  - `test/01_unit/runtime/win32_process_observation_v4_prevention_spec.spl`: `outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0` (`rc=0`, 4s)
- Inspection of `hir-shard` warm-up pool route (`native_build_main.spl:5144-5230`):
  - `src/app/cli/native_build_main.spl:5144` sets `phased_debug_allowed = native_build_phased_pools_admitted_v1(...)`.
  - `src/app/cli/native_build_output_plan.spl:200-217` **unconditionally returns `false`** (`"""Always false: phased HIR/MIR/OBJ shard pools are permanently disabled; only file -> obj is supported."""`).
  - Therefore `hir_shard_count` at `native_build_main.spl:5151` is unconditionally `0`, and `native_build_main.spl:5229` (`native_build_route_marker_v1(hir_shard_count, hir_shard_count, closure_files, "admitted", -1, 0, "admitted")`) is **permanently unreachable** on tip.
  - `scripts/bootstrap/phase-c-backend-commands.shs:410-416` likewise permanently refuses `SIMPLE_FILE_WORKERS=0` / `SIMPLE_HIR_SHARDING=1` / `SIMPLE_MIR_SHARDING=1` / `SIMPLE_MIR_SHARD_INTERFACE_HIR=1` (`rc=2`).
  - Read-only check of `cc2c5d385200` `compiler_cli_build.log` confirmed it uses `[file-worker] workers=2` (not `hir-shard` / POv4 `worker_hir_owner_start_borrowed_v1`).
- Verdict: HELD honestly as `verification_pending` under `blk_win32_pov4_stage2_rebuild`. Note that the Win32 Process Observation V4 provider itself remains active for `simple_build_runner` managed `file -> obj` workers (`src/app/bootstrap_builder/worker.spl:164-182`) and `test_runner_new/sdn_wrapper.spl`, so an owner should either retarget `crit_stage2_no_v4_refusal` to a live managed `file -> obj` POv4 consumer or formally retire the `hir-shard` criterion as obsolete.
