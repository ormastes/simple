# Windows Tip Stage-2 Verification — Lane V2 Batch B (2026-12-29)

- Worktree: `C:\dev\wt-win-vtip-b`
- Branch: `work/rel100-win-tip-stage2-close-b-20261229`
- Base: `origin/release/1.0.0` (`5c04752012be324ff21a24dd72045a064c534d80`)
- Host: Windows x86_64
- Pure-Simple Stage-2 binary (pin `cc2c5d38520034e0fee7d4f773ace4c02a3cf185`):
  - Path: `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc\simple.exe`
  - Version: `Simple v1.0.2` (slim-core; `stage2` dir contains only `simple.exe`, no `simple_test_runner.exe`; `providers` dir contains only `simple_vector_provider_levelled.dll`)
  - SHA-256: `77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`
  - `stage2-sanity.receipt`: `stage2-sanity: pass`
- Fix ancestry verified in `cc2c5d385200`:
  - `295e06f92fc` (PR #21987 `CtxWallMs.ms` unwrap): `True`
  - `df1f1430e6ad` (`env_ops.host_os` runtime query): `True`
  - `45a730ca99f` (`rt_array_bytes_basis_len` interpreter arm): `True`
  - `d40a1373f53` (`rt_process_run_owned_observed_bounded_value` interpreter arm): `True`
  - `52dcf608d55a` (`driver_single_entry_needs_closure_v1`): `True`
- Toolchains & DLL `PATH` prefix:
  1. `C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin`
  2. `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc`
  3. `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\providers\x86_64-pc-windows-msvc`
  - `LLVM_MINGW`: `C:\dev\tool\llvm-mingw-20260908-ucrt-x86_64`
  - Python: `C:\dev\tool\Python312\python.exe`
- Anti-OOM wrapper (every Stage-2 invocation):
  - `C:\dev\tool\Python312\python.exe -u C:\dev\wt-win-tip-msvc-bootstrap\scripts\resource\run-windows-job-memcap.py --max-mem-mib 4096 --timeout-seconds <T> -- ...`
- Concurrent host load note: sibling `task-6585` `full-cli` Stage-2 build was concurrently using ~50 GiB of the 64 GiB host RAM, triggering the 24 GiB build memory reserve check (`rc=3`) on `bug1_nb_stripped`.

## Summary

| # | Bug ID | Verdict | Reason |
|---|--------|---------|--------|
| 1 | `windows_host_os_depends_on_os_env_variable_2026-12-25` | HELD `verification_pending` | Stripped env (`OS` absent) **with `SIMPLE_CACHE`**: repro `2/2` PASS (`rc=0`, 116.91s, 2511.32 MiB), prev `4/4` PASS (`rc=0`, 114.47s, 2563.42 MiB). **Without `SIMPLE_CACHE`/`HOME`/`USERPROFILE`/`LOCALAPPDATA`**: fails `SCV-E-ADMISSION: package-index:publish-conflict-or-failed` (`rc=1`, 7.36s warm, 285.77 MiB) because `cache_root.spl:35-36` falls back to `/tmp/simple-cache`. Stripped `native-build` refused `rc=3` (`6358 MiB` free < `24576 MiB` reserve due to concurrent `task-6585`). Blocker `blk_native_build_stripped_env` also requires released `bin/release/x86_64-pc-windows-msvc/simple.exe`. |
| 2 | `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` | HELD `verification_pending` | `resource_governor_avail_fallback_spec.spl` PASS `17/17` (`rc=0`, 106.09s, 2776.12 MiB). PR #21987 `CtxWallMs.ms` type mismatch is **gone** (`ctx_parse_string_array` test 1 passed). However, 3/4 specs hit `panic: out of memory: object registry` under the 4 GiB Job Object cap (`ctx_parse`: 3806.00 MiB, `bdd_probe`: 3376.35 MiB, `interp_bind`: 3374.12 MiB). Blocker `blk_w3_stage4_msvc_cli` preserved. |
| 3 | `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` | HELD `verification_pending` | `ctx_capture_truncation_prevention_spec.spl` PASS `2/2` (`rc=0`, 161.02s, 3226.74 MiB); `ctx_capture_bounded_run_prevention_spec.spl` passed tests 1–2 before OOM. However, 4/5 specs (`ctx_capture_truncation`, `ctx_capture_bounded_run_prevention`, `ctx_capture_cap_boundary_prevention`, `interpreter_observed_run_extern_binding`) hit `panic: out of memory: object registry` under the 4 GiB Job Object cap (3374–3765 MiB). Blocker `blk_step4_ctx_tip_win_specs` preserved. |
| 4 | `llvm_plugin_specs_windows_surface_missing_and_timeout_2026-12-24` | HELD `verification_pending` (`confidence: candidate`) | Both strict-JIT specs timed out under the 240s / 4 GiB cap: `llvm_lib_ssa_phi_nary_join_spec.spl` (`rc=124`, 240.38s, 4068.50 MiB, `phase=hir 6/447`) and `call_origin_plugins_spec.spl` (`rc=124`, 240.17s, 795.38 MiB, `phase=parse 87/482`). Blocker `blk_w5b_lanef_rebuilt_p4_jit` preserved. |

## Detailed Evidence (UTC timestamps, exact commands, exit codes, peak commit)

### 0. Binary Probe & SCV Warm-Up

- `simple.exe --version` (cap 4096 MiB, timeout 60s): `Simple v1.0.2`, `rc=0`, `peak_commit_mib=13.39`, `timed_out=False`.
- `simple.exe test --help` (cold worktree, timeout 60s): `rc=124`, `peak_commit_mib=342.79`, `timed_out=True` (cold SCV init had not run yet).
- First `env -i` probe (`bug1_repro.sh`, MSYS2 bash injected `MSYSTEM=MINGW64` and `WINDIR=C:\WINDOWS`, `OS` absent, timeout 240s): scanned `[scv] cold-init scan start lines=68263` -> `cold-apply done entries=22147`, timed out `rc=124` at 240s / 821.84 MiB before finalizing `build/scv`.
- Subsequent Python-driven runs used an explicit `env` dict with zero `MSYSTEM` and asserted `"OS" not in env` for every `--stripped` run.

### 1. `windows_host_os_depends_on_os_env_variable_2026-12-25` (HELD `verification_pending`)

- `bug1_repro_stripped_warm` (`2026-12-29T08:51:43Z`..`08:57:18Z`):
  - `env_keys=['PATH', 'SYSTEMROOT', 'TEMP', 'TMP']`, `OS_present=False`
  - Command: `simple.exe run test/01_unit/lib/nogc_async_mut/io/env_ops_host_os_unset_env_repro_spec.spl` (timeout 900s, cap 4096 MiB)
  - Result: `rc=1`, `elapsed=335.39s`, `peak_commit_mib=404.50`, `timed_out=False` (warmed `build/scv`)
  - Output: `SCV-E-ADMISSION: package-index:publish-conflict-or-failed`
- `bug1_repro_stripped_nowarm` (`2026-12-29T08:58:18Z`..`08:58:25Z`):
  - Same stripped env (warm `build/scv`, no `SIMPLE_CACHE`)
  - Result: `rc=1`, `elapsed=7.36s`, `peak_commit_mib=285.77`, `timed_out=False`
  - Output: `SCV-E-ADMISSION: package-index:publish-conflict-or-failed`
  - Root cause noted: `src/compiler/80.driver/cache/cache_root.spl:35-36` `host_cache_base()` falls back to `"/tmp/simple-cache"` when `SIMPLE_USER_STORAGE_ROOT`, `SIMPLE_HOST_CACHE_ROOT`, `XDG_CACHE_HOME`, `HOME`, `USERPROFILE`, and `LOCALAPPDATA` are all unset.
- `bug1_repro_stripped_scache` (`2026-12-29T08:58:31Z`..`09:00:28Z`):
  - `env_keys=['PATH', 'SIMPLE_CACHE', 'SYSTEMROOT', 'TEMP', 'TMP']`, `OS_present=False`
  - Command: `simple.exe run test/01_unit/lib/nogc_async_mut/io/env_ops_host_os_unset_env_repro_spec.spl` (timeout 240s, cap 4096 MiB)
  - Result: **PASS 2/2**, `rc=0`, `elapsed=116.91s`, `peak_commit_mib=2511.32`, `timed_out=False`
  - Verdict: `SPEC FILE VERDICT: test/01_unit/lib/nogc_async_mut/io/env_ops_host_os_unset_env_repro_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 in_development=0 blocked=0 dropped=0`
- `bug1_prev_stripped` (`2026-12-29T09:00:49Z`..`09:02:43Z`):
  - `env_keys=['PATH', 'SIMPLE_CACHE', 'SYSTEMROOT', 'TEMP', 'TMP']`, `OS_present=False`
  - Command: `simple.exe run test/01_unit/lib/nogc_async_mut/io/env_ops_host_os_runtime_parity_prevention_spec.spl` (timeout 240s, cap 4096 MiB)
  - Result: **PASS 4/4**, `rc=0`, `elapsed=114.47s`, `peak_commit_mib=2563.42`, `timed_out=False`
  - Verdict: `SPEC FILE VERDICT: test/01_unit/lib/nogc_async_mut/io/env_ops_host_os_runtime_parity_prevention_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0 in_development=0 blocked=0 dropped=0`
- `bug1_nb_stripped` (`2026-12-29T09:29:06Z`..`09:35:07Z`):
  - `env_keys=['PATH', 'SIMPLE_CACHE', 'SIMPLE_LLVM_MINGW_ROOT', 'SYSTEMROOT', 'TEMP', 'TMP']`, `OS_present=False`
  - Command: `simple.exe native-build --entry test/fixtures/devhub/native_minio_binary_put/main.spl -o <scratch_tmp>\bug1_stripped_minio_put.exe` (timeout 600s, cap 4096 MiB)
  - Result: `rc=3`, `elapsed=361.22s`, `peak_commit_mib=417.70`, `timed_out=False`, `nb_exe_exists=False`
  - Output: `error: build refused: 6358 MiB of RAM/commit headroom free, below the 24576 MiB reserve (SIMPLE_BUILD_MEMORY_RESERVE_BYTES); wait for other builds to finish or lower the reserve`

### 2. `simple_run_any_spec_invalid_operands_ge_windows_2026-12-16` (HELD `verification_pending`)

All run with `SIMPLE_CACHE=<scratch_cache>`, `SIMPLE_LIB=src`, `--max-mem-mib 4096 --timeout-seconds 240`.

- `bug2_governor` (`2026-12-29T09:02:43Z`..`09:04:29Z`):
  - Command: `simple.exe run test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl`
  - Result: **PASS 17/17**, `rc=0`, `elapsed=106.09s`, `peak_commit_mib=2776.12`, `timed_out=False`
- `bug2_ctx_parse` (`2026-12-29T09:04:29Z`..`09:07:00Z`):
  - Command: `simple.exe run test/01_unit/app/mcp/ctx_parse_string_array_spec.spl`
  - Result: **FAIL**, `rc=1`, `elapsed=151.33s`, `peak_commit_mib=3806.00`, `timed_out=False`
  - Output: `it parses arrays, escapes, and bare strings ... ok` followed by `panic: out of memory: object registry: 16 bytes`
  - Note: PR #21987 resolved the prior `CtxWallMs.ms` type mismatch (`56e6b9de0c24`).
- `bug2_bdd_probe` (`2026-12-29T09:07:00Z`..`09:08:43Z`):
  - Command: `simple.exe run test/01_unit/lib/spec/bdd_atomic_probe_nil_handle_prevention_spec.spl`
  - Result: **FAIL**, `rc=1`, `elapsed=102.20s`, `peak_commit_mib=3376.35`, `timed_out=False`
  - Output: `panic: out of memory: object registry: 136 bytes`
- `bug2_interp_bind` (`2026-12-29T09:08:43Z`..`09:10:32Z`):
  - Command: `simple.exe run test/01_unit/compiler/backend/interpreter_observed_run_extern_binding_spec.spl`
  - Result: **FAIL**, `rc=1`, `elapsed=109.02s`, `peak_commit_mib=3374.12`, `timed_out=False`
  - Output: `panic: out of memory: object registry: 48 bytes` (previously ballooned to 31.35 GiB WS / 46.93 GiB PM on `56e6b9de0c24`; cleanly caught by 4 GiB cap).

### 3. `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` (HELD `verification_pending`)

All run with `SIMPLE_CACHE=<scratch_cache>`, `SIMPLE_LIB=src`, `--max-mem-mib 4096 --timeout-seconds 240`.

- `bug3_trunc` (`2026-12-29T09:10:32Z`..`09:13:16Z`):
  - Command: `simple.exe run test/01_unit/app/mcp/ctx_capture_truncation_spec.spl`
  - Result: **FAIL**, `rc=1`, `elapsed=164.30s`, `peak_commit_mib=3751.53`, `timed_out=False`
  - Output: `panic: out of memory: object registry: 48 bytes`
- `bug3_trunc_prev` (`2026-12-29T09:13:16Z`..`09:15:57Z`):
  - Command: `simple.exe run test/01_unit/app/mcp/ctx_capture_truncation_prevention_spec.spl`
  - Result: **PASS 2/2**, `rc=0`, `elapsed=161.02s`, `peak_commit_mib=3226.74`, `timed_out=False`
- `bug3_bounded_prev` (`2026-12-29T09:15:57Z`..`09:18:23Z`):
  - Command: `simple.exe run test/01_unit/app/mcp/ctx_capture_bounded_run_prevention_spec.spl`
  - Result: **FAIL**, `rc=1`, `elapsed=146.03s`, `peak_commit_mib=3765.23`, `timed_out=False`
  - Output: `it finishes an over-cap producer inside the wall budget and marks it capped ... ok`, `it reports an under-cap producer as whole and not timed out ... ok`, then `panic: out of memory: object registry: 8 bytes`
- `bug3_cap_prev` (`2026-12-29T09:18:23Z`..`09:21:05Z`):
  - Command: `simple.exe run test/01_unit/app/mcp/ctx_capture_cap_boundary_prevention_spec.spl`
  - Result: **FAIL**, `rc=1`, `elapsed=162.05s`, `peak_commit_mib=3761.75`, `timed_out=False`
  - Output: `panic: out of memory: object registry: 48 bytes`
- Shared criterion `crit_prev_interp_binding` (`bug2_interp_bind` above): **FAIL**, `rc=1`, `elapsed=109.02s`, `peak_commit_mib=3374.12`, `panic: out of memory: object registry: 48 bytes`.

### 4. `llvm_plugin_specs_windows_surface_missing_and_timeout_2026-12-24` (HELD `verification_pending`)

All run with `SIMPLE_CACHE=<scratch_cache>`, `SIMPLE_LIB=src`, `SIMPLE_JIT_STRICT=1`, `SIMPLE_JIT_SPEC_ENTRY=1`, `--max-mem-mib 4096 --timeout-seconds 240`.

- `bug4_ssa_phi` (`2026-12-29T09:21:05Z`..`09:25:06Z`):
  - Command: `simple.exe run test/01_unit/compiler/backend/llvm_lib_ssa_phi_nary_join_spec.spl`
  - Result: **TIMEOUT**, `rc=124`, `elapsed=240.38s`, `peak_commit_mib=4068.50`, `timed_out=True`
  - Progress reached: `phase=hir done=6/447 current=compiler.hir.hir_types`
- `bug4_call_origin` (`2026-12-29T09:25:06Z`..`09:29:06Z`):
  - Command: `simple.exe run test/01_unit/compiler/backend/call_origin_plugins_spec.spl`
  - Result: **TIMEOUT**, `rc=124`, `elapsed=240.17s`, `peak_commit_mib=795.38`, `timed_out=True`
  - Progress reached: `phase=parse done=87/482 current=src/compiler/00.common/data/attribute_schema_v1.spl`

## Key Follow-Up Findings

1. **Stage-2 interpreter `object registry` OOM under 4 GiB cap:** 6 distinct specs (`ctx_parse_string_array_spec`, `bdd_atomic_probe_nil_handle_prevention_spec`, `interpreter_observed_run_extern_binding_spec`, `ctx_capture_truncation_spec`, `ctx_capture_bounded_run_prevention_spec`, `ctx_capture_cap_boundary_prevention_spec`) hit `panic: out of memory: object registry: <8..136> bytes` at 3.3–3.8 GiB peak commit in `cc2c5d385200` Stage-2 `simple.exe run`. Notice even tiny static source-reading specs (`bdd_probe` and `interp_bind`) blow past 3.3 GiB inside the pure-Simple interpreter.
2. **Stripped-env cache fallback:** When `SIMPLE_USER_STORAGE_ROOT`, `SIMPLE_HOST_CACHE_ROOT`, `XDG_CACHE_HOME`, `HOME`, `USERPROFILE`, `LOCALAPPDATA`, and `SIMPLE_CACHE` are all unset on Windows, `src/compiler/80.driver/cache/cache_root.spl:35-36` returns `"/tmp/simple-cache"`, and `simple.exe run` fails with `SCV-E-ADMISSION: package-index:publish-conflict-or-failed`.
3. **PR #21987 verified effective:** The prior `CtxWallMs.ms` type mismatch at `src/app/mcp/main_lazy_ctx_tools.spl:1155:18` no longer occurs on `cc2c5d385200`.
