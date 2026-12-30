# Windows Tip Stage-2 Verification Evidence — Batch C (2026-12-29)

- **Lane:** V3 (Windows Tip Verifier C)
- **Worktree:** `C:\dev\wt-win-vtip-c`
- **Branch:** `work/rel100-win-tip-stage2-close-c-20261229`
- **Base commit (`origin/release/1.0.0`):** `25fc028915212ad7ccdc34644859571e2d4905da`
- **Bootstrap pin commit (`C:\dev\wt-win-tip-msvc-bootstrap`):** `cc2c5d38520034e0fee7d4f773ace4c02a3cf185`
- **Build mode policy:** strict `file -> obj` only (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD` unset)
- **Anti-OOM wrapper:** `C:\dev\tool\Python312\python.exe C:\dev\wt-win-tip-msvc-bootstrap\scripts\resource\run-windows-job-memcap.py --max-mem-mib 4096 --timeout-seconds <240|420|120> -- ...`

## Binaries & Provenance

| Artifact | Path | Size (bytes) | SHA-256 |
| --- | --- | ---: | --- |
| Stage-2 MSVC `simple.exe` (`cc2c5d385200`) | `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc\simple.exe` | 76340224 | `77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991` |
| Phase-1 Rust seed `simple.exe` (`cc2c5d385200`) | `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\src\compiler_rust\target\bootstrap.generations\696a88aa57d0ddcaed65612975fe2b5505c0cb752a0564bf49b6bb2ff6c43e21-28dc10bae490cafb8f225d1d977557083535c1ec319d954263741cdeac2c57e9\simple.exe` | 23369216 | `7552ab684053b89c217600870ab6f696c024d61a2e01ee6baeced86e5eb84c67` |

Mandatory 3-dir DLL `PATH` prefix used for Stage-2 invocations (with `/c/dev/tool/Python312` prepended before MSYS Python):
1. `C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin`
2. `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc`
3. `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\providers\x86_64-pc-windows-msvc`

Provenance diff (`git diff --name-only cc2c5d385200..25fc0289152` over target specs, drivers, and bug shards):
- Only `test/01_unit/compiler/hir/field_index_erased_receiver_spec.spl` changed (`--threads 1` -> `--threads 2`).
- `scripts/check/check-trace-query-p0.shs`, `test/03_system/app/traceability/*`, `src/compiler_rust/driver/src/cli/native_build.rs`, `src/app/cli/file_worker_pool_refusal.spl`, and all other target specs are byte-identical between `cc2c5d385200` and `25fc0289152`.

`stage2-provenance.receipt` reports `stage2-provenance: pure-simple` and `stage2-sanity.receipt` reports `stage2-sanity: pass` for candidate `77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`.

## Summary Verdicts

| Bug ID | Severity | Verdict | Key Finding |
| --- | --- | --- | --- |
| `trace_seed_lacks_owned_process_v3_adapter_2026-11-06` | P2 | **HOLD `verification_pending`** | Fresh `cc2c5d385200` Rust seed passes `check-trace-query-p0.shs` as written with no override (`p0 13/13`, `refs 3/3`, `authority 4/4`, exit 0), and all 8 trace locators exist. Still held: `bin/simple.exe` is not redeployed (`Test-Path` = `False`), 3 historical `result=fail` receipts remain (`refused_contradictory_fail`), and no `close_evidence` spec line exists. |
| `bootstrap_stage2_seed_parent_retention_oom_2026-10-22` | P3 | **HOLD `verification_pending`** | Fresh `cc2c5d385200` seed->Stage-2 strict `file -> obj` build completed all 2,033 modules at `peak_rss_kib=1830412` (`1.75 GiB`) and `peak_job_commit_kib=1933452` (`1.84 GiB`), `exit_status=0`. Still held: `blk_seed_parent_and_surface_rss` also requires bounding pure-Simple Stage-2 SCV surface-phase growth (`stage2-compiler-tests.log` has only 11 admission/metadata lines, no `compiler_cli_build` surface-phase RSS curve), no `close_evidence` `_spec.spl` files exist, and build ran on a 64 GiB host under a 54,000,000 KiB cap. |
| `native_build_threads1_specs_vs_fail_closed_pool_2026-12-22` | P2 | **HOLD `verification_pending`** | Fresh seed `--mode=interpreter` passes `native_build_pool_refusal_spec.spl` (20/20) and `windows_release_1_0_0_native_verification_acceptance_spec.spl` static checks (3/3 pass, 3 pending). Fresh Stage-2 `--version` passes, but all 6 Stage-2 spec/probe runs timed out (`rc=124`, 120-240s) in SCV cold-init/startup before executing test bodies. `field_index_erased_receiver_spec.spl` is Unix-only; `native_build_hir_sharding_spec.spl` requires phased flags (not run). Commit `57f8649f445` also removed `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` from 39 specs and admitted explicit `--threads 1`. |

## Detailed Command Logs

### 1. `trace_seed_lacks_owned_process_v3_adapter_2026-11-06`

- **Command (2026-12-29T09:34:31Z -> 2026-12-29T09:40:59Z, 6m29s):**
  ```sh
  run-windows-job-memcap.py --max-mem-mib 4096 --timeout-seconds 420 -- \
    C:/dev/tool/Git/bin/bash.exe scripts/check/check-trace-query-p0.shs <cc2c5d385200-seed-simple.exe>
  ```
- **Result:** `exit=0`, `peak_commit_mib=1303.21`, `limit_mib=4096`, `timed_out=False` (no `SIMPLE_TRACE_QUERY_TEST_COMMAND` override, no fallback to `run`).
- **Verdicts:**
  - `SPEC FILE VERDICT: test/03_system/app/traceability/feature/trace_query_p0_spec.spl outcome=OK declared>=13 executed=13 passed=13 failed=0 skipped=0 blocked=0 dropped=0`
  - `SPEC FILE VERDICT: test/03_system/app/traceability/feature/trace_query_refs_spec.spl outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0`
  - `SPEC FILE VERDICT: test/03_system/app/traceability/feature/trace_query_authority_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0`
  - `PASS — 3 trace-query spec(s) checked (p0 + refs + authority, staged-declaration fixture index)`
- **Static checks:**
  - `C:\dev\wt-win-vtip-c\bin\simple.exe` exists: `False` (`blk_windows_bin_simple_exe_redeploy_20261221` remains open).
  - All 8 locator paths in `doc/08_tracking/trace/features/simple_traceability_sdn_slop.sdn` exist (`src/app/test_runner/nogc_sync_mut/test_db_compat.spl`: `True`).
  - `src/compiler_rust/compiler/src/interpreter_extern/process_owned_v3.rs` is present in source tree.
- **Historical fail receipts preserved:** `rcpt_g2_trace_p0_linux_20261221`, `rcpt_winl2_trace_p0_deployed_seed_20261224`, `rcpt_winv1_trace_p0_deployed_seed_20261226`.

### 2. `bootstrap_stage2_seed_parent_retention_oom_2026-10-22`

- **Source logs (read-only from `C:\dev\wt-win-tip-msvc-bootstrap`):**
  - `stage2-native-build.log.rss.env`:
    - `status=complete`, `exit_status=0`, `primary_exit_status=0`, `root_exit_raw=0x0`, `abnormal_exit_ntstatus=0x0`
    - `peak_rss_kib=1830412` (`1.75 GiB`)
    - `peak_job_commit_kib=1933452` (`1.84 GiB`)
    - `samples=47347`, `compiler_jobs=4`, `rss_cap_enforced=1`, `rss_limit_kib=54000000`, `host_total_kib=66865260`, `quiescent=1`
  - `stage2-native-build.log`:
    - `[native-build] compiled=2033 reused=0 failed=0 scope=scope-7af473b3acef16d3`
    - `Build complete: 2033 compiled, 0 cached, 0 failed`
    - `Time: 5040.9s compile + 11.5s link = 5052.4s total`
  - `stage2-compiler-tests.log`: 11 lines (publication admission, metadata receipts, C admission receipt; no `compiler_cli_build` SCV surface-phase RSS curve).
- **Code check:** Commit `b4162be8e85` (`compile_file_safe_to_path`, `clear_thread_local_compile_caches`) is present in `src/compiler_rust/compiler/src/pipeline/native_project/compiler.rs` (lines 526, 594, 1239, 1280, 1446, 1920).
- **Why held:** `blk_seed_parent_and_surface_rss` still requires bounding Stage-2 SCV surface-phase growth (2026-11-13 addendum) and `check-bug-close-evidence.shs` requires distinct existing `_spec.spl` reproducer + prevention specs (`crit_stage2_32gb_completes.test_ref` is currently a `.md` doc).

### 3. `native_build_threads1_specs_vs_fail_closed_pool_2026-12-22`

| Case | Runtime | Started (UTC) | Cap | Exit | Peak Commit (MiB) | Outcome / Notes |
| --- | --- | --- | --- | ---: | ---: | --- |
| `s2_version` | Stage-2 MSVC | `2026-12-29T09:34:31Z` | 4096 MiB / 240s | 0 | 13.38 | `Simple v1.0.2` |
| `pool_refusal_s2_run` | Stage-2 MSVC `run` | `2026-12-29T09:34:31Z` | 4096 MiB / 240s | 124 | 346.12 | Timed out in `[scv] cold-init scan progress=60000/68264 events=15512` |
| `pool_refusal_seed_interp` (direct `CreateProcess`) | Phase-1 seed | `2026-12-29T09:38:31Z` | 4096 MiB / 240s | 1 | n/a | `WinError 206` (seed path exceeded MAX_PATH via direct `CreateProcess`) |
| `pool_refusal_seed_interp` (via `bash.exe`) | Phase-1 seed (`interpreter`) | `2026-12-29T09:45:05Z` | 4096 MiB / 240s | 0 | 205.97 | `SPEC FILE VERDICT: ... outcome=OK declared>=20 executed=20 passed=20 failed=0 skipped=0 blocked=0 dropped=0` (2s) |
| `win_argv_exit_s2` | Stage-2 MSVC `run` | `2026-12-29T09:38:32Z` | 4096 MiB / 240s | 124 | 703.46 | Finished `[scv] cold-apply done entries=22147`, then timed out |
| `native_rc_level3_s2` | Stage-2 MSVC `run` | `2026-12-29T09:42:32Z` | 4096 MiB / 240s | 124 | 258.87 | Timed out before creating `build/test/native_rc_level3_*` |
| `reexport_enum_array_s2` | Stage-2 MSVC `run` | `2026-12-29T09:46:32Z` | 4096 MiB / 240s | 124 | 258.59 | Timed out before creating `enum-array-spec-*` |
| `s2_test_pool_refusal` | Stage-2 MSVC `test` | `2026-12-29T09:50:54Z` | 4096 MiB / 120s | 124 | 259.00 | Timed out in `[scv] cold-init scan progress=10000/47278 events=8715` (`checkpoint rows=0`) |
| `seed_win_release_acceptance_static` | Phase-1 seed (`interpreter`) | `2026-12-29T09:52:54Z` | 4096 MiB / 120s | 0 | 197.97 | `outcome=OK declared>=6 executed=6 passed=3 failed=0 skipped=3 blocked=0 dropped=0` (`WINDOWS_REL_1_0_0_NATIVE_BINARY` unset) |
| `s2_native_build_hello_probe` | Stage-2 MSVC `native-build --threads 1` | `2026-12-29T09:52:56Z` | 4096 MiB / 120s | 124 | 194.49 | Timed out with zero stdout |

Additional observations:
- `test/01_unit/compiler/hir/field_index_erased_receiver_spec.spl` is tagged `# @tag:unix` (uses `/bin/mkdir`, `/bin/rm`, `/usr/bin/env`, `starts_with("/")`) and was updated between `cc2c5d385200` and `25fc0289152` to pass `--threads 2`.
- `test/02_integration/compiler/driver/native_build_hir_sharding_spec.spl` sets `SIMPLE_HIR_SHARDING`/`SIMPLE_PARSE_SHARDING`; not run because this lane forbids phased/sharded debug builds (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD` unset).
- Commit `57f8649f445` (2026-12-27) removed `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` from 39 specs (including `pure_simple_windows_argv_exit_provider_spec.spl`, `windows_release_1_0_0_native_verification_acceptance_spec.spl`, `native_reexport_enum_array_spec.spl`, and `native_rc_level3_spec.spl`) and admitted explicit `--threads 1` on the 1-worker `file -> obj` pool.
- Zero `result=fail` receipts were fabricated or removed; Stage-2 timeouts before test execution are recorded as `result=not_run`, `executed_count=0`.
