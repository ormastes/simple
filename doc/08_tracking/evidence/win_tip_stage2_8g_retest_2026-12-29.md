# Windows Tip Stage-2 8 GiB Retest — Lane V4 (2026-12-29)

- Worktree: `C:\dev\wt-win-vtip-d`
- Branch: `work/rel100-win-tip-stage2-8g-retest-20261229`
- Base / checkout SHA: `origin/release/1.0.0` (`de849af4a9e504635864e8cdd05b9ae0075d5598`)
- Host: Windows x86_64 (`63.77 GiB` physical RAM)
- Pure-Simple Stage-2 MSVC binary:
  - Source pin (`source_sha`): `cc2c5d38520034e0fee7d4f773ace4c02a3cf185`
  - Path: `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc\simple.exe`
  - SHA-256 (`artifact_digest`): `77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`
- Environment:
  - Strict `file -> obj` (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD` unset)
  - `SIMPLE_LIB=src`, `SIMPLE_CACHE=<scratch_cache>` (removed after run)
  - 3-dir DLL `PATH` prefix (`clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin`, `stage2\x86_64-pc-windows-msvc`, `providers\x86_64-pc-windows-msvc`) plus `C:\dev\tool\Git\usr\bin` and `C:\dev\tool\msys2\usr\bin`
  - Anti-OOM wrapper: `C:\dev\tool\Python312\python.exe -u C:\dev\wt-win-tip-msvc-bootstrap\scripts\resource\run-windows-job-memcap.py --max-mem-mib 8192 --timeout-seconds <T> -- <stage2> run <spec>`
  - Sequential execution with `free physical RAM >= 10 GiB` guard checked before every run.

## Summary & Bug Verdicts

| Bug ID | Verdict | Reason |
|--------|---------|--------|
| `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` | **HELD `verification_pending`** | `ctx_parse_string_array_spec.spl` cleared the 4 GiB OOM ceiling (`4886.71 MiB`) and passed tests 1 & 3, but test 2 (`elapsed_ms < 2000`) failed `Error: Expected true`. Both static prevention specs (`bdd_atomic_probe_nil_handle_prevention_spec.spl` at `7991.24 MiB` and `interpreter_observed_run_extern_binding_spec.spl` at `7801.07 MiB`) still hit `panic: out of memory: allocation registry: 48 bytes` even under 8 GiB. Blocker `blk_w3_stage4_msvc_cli` preserved. |
| `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` | **HELD `verification_pending`** | Raising the cap from 4 GiB to 8 GiB turned 2 prior OOMs into clean passes: `ctx_capture_truncation_spec.spl` **PASS 4/4** (`4679.84 MiB`) and `ctx_capture_cap_boundary_prevention_spec.spl` **PASS 5/5** (`4590.77 MiB`). However, `ctx_capture_bounded_run_prevention_spec.spl` timed out (`rc=124`, `360.27s`, `2210.73 MiB`) in HIR lowering (`phase=hir 64/187`), and shared `interpreter_observed_run_extern_binding_spec.spl` OOM'd at `7801.07 MiB`. Blocker `blk_step4_ctx_tip_win_specs` preserved. |

## SCV Snapshot Warm-Up (Step A)

| Run | UTC Window | Free RAM Before / After | Exit | Pass/Fail | Elapsed | Peak Commit MiB | Result |
|-----|------------|-------------------------|------|-----------|---------|-----------------|--------|
| `test/01_unit/lib/nogc_async_mut/io/env_ops_host_os_unset_env_repro_spec.spl` | `10:36:25Z`–`10:46:58Z` | `40.09` / `44.23 GiB` | `0` | `2/0` | `632.81s` | `2697.42` | Finalized `build/scv/snapshots/scv-revision-v2-f775f48a29e55740c3d4a29b1a47dfd4e735b76133d0f5fc97523e5f30c6ae63`; `outcome=OK` |

*Note: two earlier attempts (`prewarm_env_ops` at 420s during high concurrent RAM load, and two initial 360s spec launches before snapshot finalization) timed out while writing `.tmp.*` snapshot dirs and are excluded from the bug receipts below.*

## 8 GiB Sequential Spec Matrix (Step B)

All 6 specs ran one-by-one under `--max-mem-mib 8192 --timeout-seconds 360` against the finalized SCV snapshot above:

| # | Spec | UTC Window | Free RAM Before / After | Exit | Pass/Fail | Elapsed | Peak Commit MiB | Timed Out | 4 GiB Prior (Lane V2) | 8 GiB Key Output |
|---|------|------------|-------------------------|------|-----------|---------|-----------------|-----------|-----------------------|------------------|
| 1 | `test/01_unit/app/mcp/ctx_parse_string_array_spec.spl` | `10:46:58Z`–`10:50:09Z` | `44.23` / `43.39 GiB` | `1` | `2/1` | `190.86s` | `4886.71` | `False` | `FAIL` (`3806.00 MiB`, object registry OOM) | Tests 1 & 3 `ok`; test 2 `parses an element with many escaped quotes correctly and fast ... FAILED` (`Error: Expected true`; line 99 asserts `elapsed_ms < 2000`) |
| 2 | `test/01_unit/lib/spec/bdd_atomic_probe_nil_handle_prevention_spec.spl` | `10:50:09Z`–`10:52:39Z` | `43.39` / `40.53 GiB` | `1` | `0/0` | `149.83s` | `7991.24` | `False` | `FAIL` (`3376.35 MiB`, object registry OOM) | `panic: out of memory: allocation registry: 48 bytes` |
| 3 | `test/01_unit/compiler/backend/interpreter_observed_run_extern_binding_spec.spl` | `10:52:39Z`–`10:55:33Z` | `40.53` / `37.91 GiB` | `1` | `0/0` | `173.95s` | `7801.07` | `False` | `FAIL` (`3374.12 MiB`, object registry OOM) | `panic: out of memory: allocation registry: 48 bytes` |
| 4 | `test/01_unit/app/mcp/ctx_capture_truncation_spec.spl` | `10:55:33Z`–`10:58:47Z` | `37.92` / `30.89 GiB` | `0` | `4/0` | `194.06s` | `4679.84` | `False` | `FAIL` (`3751.53 MiB`, object registry OOM) | `SPEC FILE VERDICT: ... outcome=OK declared>=4 executed=4 passed=4 failed=0` |
| 5 | `test/01_unit/app/mcp/ctx_capture_bounded_run_prevention_spec.spl` | `10:58:47Z`–`11:04:47Z` | `30.89` / `14.65 GiB` | `124` | `0/0` | `360.27s` | `2210.73` | `True` | `FAIL` (`3765.23 MiB`, object registry OOM) | Stalled at `phase=hir done=64/187 current=lib.nogc_sync_mut.sffi.host_heap` (`elapsed_ms=98805`) until 360s timeout |
| 6 | `test/01_unit/app/mcp/ctx_capture_cap_boundary_prevention_spec.spl` | `11:04:47Z`–`11:09:22Z` | `14.65` / `14.02 GiB` | `0` | `5/0` | `274.33s` | `4590.77` | `False` | `FAIL` (`3761.75 MiB`, object registry OOM) | `SPEC FILE VERDICT: ... outcome=OK declared>=5 executed=5 passed=5 failed=0` |

## Path Corrections

Two spec paths in the task prompt mapped to their actual repository/shard paths:
- `test/01_unit/lib/spec/bdd_atomic_probe_nil_handle_prevention_spec.spl` (not `test/01_unit/std/spec/...`)
- `test/01_unit/compiler/backend/interpreter_observed_run_extern_binding_spec.spl` (not `test/01_unit/compiler/interpreter/...`)

## Key Findings (4 GiB Cap Artifact vs Real Defects)

1. **Three specs were genuine 4 GiB-cap victims (`4.59`–`4.89 GiB` working set):**
   - `ctx_capture_truncation_spec.spl` passed `4/4` (`4679.84 MiB`).
   - `ctx_capture_cap_boundary_prevention_spec.spl` passed `5/5` (`4590.77 MiB`).
   - `ctx_parse_string_array_spec.spl` completed all 3 tests (`4886.71 MiB`), passing 1 & 3 and failing only test 2 (`Error: Expected true`, where line 99 asserts `elapsed_ms < 2000`).
2. **Two static source-reading specs are real unbounded memory leaks (> 8 GiB):**
   - `bdd_atomic_probe_nil_handle_prevention_spec.spl` (`7991.24 MiB`) and `interpreter_observed_run_extern_binding_spec.spl` (`7801.07 MiB`) both died with `panic: out of memory: allocation registry: 48 bytes` immediately after printing their `describe` header — even though both only read small `.spl` files and call `.contains(...)`. Both specs omit `describe, it, expect` from their `use std.spec.{step}` import (unlike the passing specs which import `describe, it, expect, step`), worth investigating separately as an interpreter leak on that path.
   - Note: `interpreter_observed_run_extern_binding_spec.spl` previously ballooned to `31.35 GiB WS / 46.93 GiB PM` on Stage-2 `56e6b9de0c24`.
3. **One spec stalled in HIR lowering:**
   - `ctx_capture_bounded_run_prevention_spec.spl` reached `phase=hir done=64/187 current=lib.nogc_sync_mut.sffi.host_heap` at `98.8s`, then made no further progress before hitting the `360s` timeout (`peak_commit_mib=2210.73`).
