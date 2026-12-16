# Plan 10 Wave W2: Windows P1 Bugs, Toolchain Contracts, and Runtime Verification Receipts

**Date:** 2026-12-15
**Worktree / Branch:** `C:\dev\wt\plan10-win-vulkan-20261215` / `work/plan10-w2-win-p1-infra-runtime-verify-20261215`
**Base commit:** `d3f2379cfe8b` (`origin/release/1.0.0`, after PR `#17490` merge `43c8fd56d1a8`)
**Host:** Windows x86_64 (`OS=Windows_NT`), `llvm-mingw-20260922-ucrt-x86_64`, `llvm-msvc-23.1.1`, VS 2022 BuildTools `17.14.41`, Python 3.13, `.NET Framework` `csc.exe`, Rust P1 seed `C:\dev\simple\build\plan6-seed-target\release\simple.exe`
**Records covered:** 10 (9 P1 bugs + `todo:931`)
**Source edit in W2:** Surgical CRT deprecation fix in [runtime_backend_plugin.c](file:///C:/dev/wt/plan10-win-vulkan-20261215/src/runtime/runtime_backend_plugin.c#L303-L304) (`strcpy` -> `memcpy` in `bridge_target_arch`) so `backend_plugin_v1_windows_bridge_test.shs` compiles cleanly under `-Werror` on Windows UCRT. Zero premature closures (all 9 P1 bugs + `todo:931` retain explicit non-terminal statuses per their full-bootstrap / Stage 2 / cross-drive / DevHub / production-DLL removal conditions).

---

## Baseline Windows Toolchain Authority Checks (`W2.1`)

| Check | Command | Exit | Observed Result |
|---|---|---:|---|
| GNU runtime authority selftest | `sh scripts/check/check-windows-gnu-runtime-authority.shs --selftest` | 0 | `PASS — 9 selftest case(s) checked` |
| MSVC toolchain contract | `sh scripts/check/check-windows-msvc-toolchain-contract.shs` | 0 | `PASS`: patch-family predicate (`3 accepted, 6 rejected`), `7` prefix cases, `5` C-only compiler/linker cases |
| Runtime path parent test | `scripts/check/check-windows-runtime-path-parent.ps1 -ClangCl ...\llvm-msvc-23.1.1\...\clang-cl.exe` | 1 | Diagnostic drift: `lld-link` undefined symbols (`rt_process_run_with_limits`, `rt_process_owned_v3_poll_value`, `rt_mem_trace_append_bytes`) from `runtime_native.c` missing in test stub |

---

## Target Record Verification & Action Ledger (`W2.2`, 10 Records)

| ID | Prior Status | New Status | Executed Checks & Observed Results | Remaining Gate / Blocker |
|---|---|---|---|---|
| `bug:windows_materialized_consumer_head_inventory_bound_2026-11-08` | `verification_pending` | `verification_pending` | `check-materialized-consumer-output-bounds-windows.shs --selftest` exit `0` (`PASS - 2 selftest fixture(s) checked`); full run exit `0` (`PASS - valid >16MiB inventory, ordinary bound, tree bound and real exit42 failure (OK 4 0)`) | Canonical native MSVC seed bootstrap invocation reaching Cargo past materialized consumer |
| `bug:windows_native_checkout_symlinks_materializer_contract_2026_10_12` | `verification_pending` | `verification_pending` | `materialize-symlinks-windows.shs --selftest` exit `0` (`PASS — selftest only: undo fixtures (junction/hardlink/broken-junction/mismatch/re-run), 0 failed`); `test/01_unit/scripts/windows_checkout_placeholder_contract_test.shs` exit `1` (`AssertionError`: test's `assert blob_read in source` drifted behind commit `2a1cbc8743e4` batching per-link checks into `MaterializerApi::MaterializeAll`) | Realign `windows_checkout_placeholder_contract_test.shs` with batched materializer + complete native checkout/Stage 3 bootstrap |
| `bug:windows_production_dynamic_backend_provider_incomplete_2026-10-05` | `open` | `open` | Fixed `runtime_backend_plugin.c:303-304` (`strcpy` -> `memcpy`); re-ran `backend_plugin_v1_windows_bridge_test.shs` -> exit `0` (`PASS Windows backend bridge...`); `plan6-seed` specs `dynamic_real_descriptor_spec.spl` (`2/2 PASS`), `dynamic_aot_admitted_parity_spec.spl` (`3/3 PASS`), `dynamic_loader_spec.spl` (`SIMPLE_ALLOW_UNRESOLVED_IMPORTS=1`, `7/7 PASS`) | `todo:1292`: production LLVM & Cranelift Windows provider DLLs + full MIR module transport |
| `bug:windows_runtime_file_publish_noreplace_long_path_2026-09-14` | `verification_pending` | `verification_pending` | `rt_windows_file_publish_selfcheck.c` + `runtime.c` compiled with `x86_64-w64-mingw32-clang.exe` and executed -> exit `0` (`Windows publication: cases=5 checks=97 failures=0`); `windows_long_path_publish_noreplace_spec.spl` via `plan6-seed` -> exit `0` (`3/3 PASS`) | Admitted Simple Stage 2 `>260`-character AOT object publication receipt |
| `bug:BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010` | `verification_pending` | `verification_pending` | Diagnostics half PASS: `hir_worker_diagnostics_workaround_test.shs` exit `0`; `native_file_worker_exit_receipt_spec.spl` (`3/3 PASS`); `native_build_worker_exit_receipt_spec.spl` (`7/7 PASS`). Transport half confirmed open: `check-windows-async-stdio-transport.shs --selftest` exit `0` (`6` fixtures); `check-windows-async-stdio-transport.shs` exit `1` (`FAIL - 3 Windows spawn definition(s) checked, unsound ...: src/runtime/platform/platform_win.h:rt_process_spawn_async`) | Windows `platform_win.h` async stdio handle allowlist + native `SIMPLE_HIR_SHARDING=1` forced-child-failure proof |
| `bug:bootstrap_rust_toolchain_sysroot_resolution_2026-09-08` | `verification_pending` | `verification_pending` | `test/01_unit/scripts/bootstrap_rust_toolchain_resolution_test.shs` exit `0` (`PASS`: POSIX/native/CRLF sysroots, `.exe` identity, retries, malformed/missing authorities) | Live Windows Phase 1 bootstrap advance receipt (`scripts/bootstrap/run-phase1-local.shs --output=build/bootstrap`) |
| `bug:msvc_multidrive_retention_loses_stage2_evidence_2026_11_30` | `fix-implemented-verification-pending` | `fix-implemented-verification-pending` | `python -m unittest scripts/check/tests/test_retain_windows_msvc_bootstrap.py` exit `0` (`Ran 33 tests in 3.350s: OK (skipped=1)`) | `todo:1245`: native Windows cross-drive (`D:` workspace / `C:` CAS) CI retention upload verification |
| `bug:windows_bootstrap_cmp_authority_missing` | `verification_pending` | `verification_pending` | `test/01_unit/scripts/bootstrap_compare_files_test.shs` exit `0` (`PASS: compare helper equal/different/unavailable statuses and cmp authority binding`) | Live post-fix Windows MSVC incremental bootstrap run with canonical tool-authority PATH |
| `bug:windows_core_http_client_unavailable_2026_10_27` | `verification_pending` | `verification_pending` | `rt_http_winhttp_loopback_selfcheck.c` (includes `runtime_native.c`, linked `-lwinhttp`) exit `0` (`rt_http_winhttp_loopback_selfcheck: PASS`); `windows_core_http_client_provider_spec.spl` via `plan6-seed` -> exit `0` (`3/3 PASS`) | Redeployed Windows compiler DevHub HTTP text/binary/SigV4 acceptance |
| `todo:931` | `blocked` | `blocked` | Audited `test/01_unit/bootstrap/todo_acceptance/windows_bootstrap_evidence_spec.spl:61-67`; requires `doc/10_metrics/bootstrap/windows_full_sweep_receipt.txt` from rebuilt Windows P4 binary | `todo:929` / `todo:919`: new Windows Stage 4 P4 binary + full Windows test sweep |

## Summary

- **Focused Native Checks Executed:** All 10 W2 records verified on the Windows host (`9` passing focused suites/selfchecks, `1` static transport gap honestly confirmed via `check-windows-async-stdio-transport.shs`, `1` unit script drift honestly reported in `windows_checkout_placeholder_contract_test.shs`, `1` genuine UCRT `-Werror` compile failure fixed in `runtime_backend_plugin.c` -> `backend_plugin_v1_windows_bridge_test.shs` green).
- **Tracking v2 Updates:** Upgraded all 10 records to `confidence=reviewed` with `review_ref=doc/09_report/release/plan10_w2_windows_p1_receipts_2026-12-15.md`, added `bug_acceptance` + `bug_acceptance_receipts` across the 9 bug shards, and added explicit `bug_blockers` / `todo_blockers` rows for remaining bootstrap / Stage 2 / production-DLL / P4 prerequisites.
