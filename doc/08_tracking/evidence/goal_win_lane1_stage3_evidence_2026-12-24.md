# Windows lane 1: Stage-3 evidence for four bugs (2026-12-24)

- Host: Windows 11 x86_64 (DESKTOP-VMF96U6), Git Bash.
- Worktree source: `785fc612001fe8d03c238590cb10a194ecfa557c` (origin/release/1.0.0, fresh worktree, `build/scv` absent at the start).
- S3: Stage-3 MSVC full-entry (`main.spl`) core_host_slim binary, `--profile=dev`, `Simple v1.0.0-rc.1`,
  sha256 `3d6ae5e40f8c335fc1da88bef8ed2955ba5f2dc9e278e28b2be73081eb6dc9a3`, built from `dea13bee856` plus
  patches that are now on release. It is not an admitted Stage 3. `dea13bee856` is not an ancestor of the
  worktree head, so it compiled the worktree's stdlib.
  `git merge-base --is-ancestor 2f79e4dad540 dea13bee856` returns 0 (yes).
- Seed: `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`, built 2026-12-10, sha256
  `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` (used read-only).
- Toolchain for links: `scripts/setup/windows-msvc-bootstrap-env.shs` plus `clang+llvm-23.1.1-x86_64-pc-windows-msvc/bin` first on PATH.
- Memory was measured by a PowerShell watcher that sampled the working set of the process tree every 0.5 s.
- The host was not idle. Another lane's phase3-a native-build ran at the same time, and so did two other S3 `run` processes, each at about 7 GB.

## 1. Gate: native hello

| Attempt | Command | Result |
|---|---|---|
| A | `S3 native-build --backend cranelift --refresh-source-authority --entry-closure --entry test/fixtures/repro/rel100_c21f_b/hello.spl --runtime-bundle core-c-bootstrap --output build/lane1/hello.exe` (cold `build/scv`) | rc=0xC0000409, wall 1340 s, peak tree 2445 MB. The worker hit the NAMED TRAP `spl_cranelift_new_aot_module_config_v2`: this producer links the core-c-bootstrap Cranelift trap stubs. |
| B | same with `--backend llvm --target x86_64-pc-windows-msvc`, msys2 `lld-link` first on PATH | rc=1, 108 s. msys2 `lld-link` exited 0xC0000135. This is an environment fault, not a receipt. |
| C | B with the MSVC env and LLVM 23.1.1 first on PATH (warm `build/scv`) | rc=0, 92 s, peak tree 2080 MB. `hello.exe` sha256 `4c1c4b7897ee767869bf6c31cf6d5ae8231d1d0b74d9fd077774ac03f3e372d5`; `./hello.exe` printed `hello native`, rc=0. |

Gate verdict: PASS through the LLVM backend. Cranelift is not available in this S3.

## 2. windows_scv_inventory_cold_init_memory_2026-11-07: FAIL receipt

Attempt A is the exact resume command, run with `build/scv` absent. Results:

- SCV cold init: the scan covered 112357 lines and 55586 events. Cold-apply and decode followed.
- Phases after that: parse, HIR and MIR took about 5 s in the worker, and codegen then trapped.
- Totals: wall 1340 s (target < 30 s), peak tree 2445 MB (target < 1 GB), rc != 0.

The warm LLVM run (C) is not a cold-init measurement: 92 s and 2080 MB. A receipt was added, and the blocker and status stay.

Owner note: the condition names `--backend cranelift`, which a core-c-bootstrap-linked S3 cannot run.

## 3. s3_parse_selected_result_freed_by_transient_scope_2026-11-02: CLOSED

- At `dea13bee856`, `parse_exact_frontend_selected_v1` contains no `rebox`. Its path is begin, parse, pause,
  `rt_transient_heap_promote(parsed)`, end, then `parsed` is returned. In AOT mode there is no unscoped early
  return; it panics instead. `parse_full_frontend_selected_v1` delegates to it.
- S3 native-build of hello (C) parsed, lowered, linked and ran with rc=0. The S3 native-build of the process
  capture fixture (section 4) parsed its whole import closure and reached MIR, with no parse-result unwrap panic.
- What is inferred: native-build does not print the `[parse_source]` log line, so the call is shown by the
  AOT-only code path, not by a log line.
- Seed `--mode=interpreter`:
  - `test/01_unit/runtime/transient_scope_result_return_spec.spl`: 2/2 PASS (rc=0, 9.5 s).
  - `test/01_unit/compiler/80.driver/parse_selected_result_rebox_scope_spec.spl`: 3/3 PASS (rc=0, 4.2 s).
- `S3 test test/01_unit/runtime/transient_scope_result_return_spec.spl` printed nothing in 949 s and was stopped. That run has no verdict; it is not a failure.
- `close_evidence reproducer=test/01_unit/runtime/transient_scope_result_return_spec.spl prevention=test/01_unit/compiler/80.driver/parse_selected_result_rebox_scope_spec.spl`
- Known gap: the criterion `transient_scope_spec` names `test/01_unit/compiler/80.driver/transient_scope_result_return_spec.spl`,
  which does not exist. The spec is at `test/01_unit/runtime/` (log line 4). The row was left unchanged.

## 4. nativeall_process_capture_tuple_provider_missing_2026_11_06: FAIL receipt

`SIMPLE_MEM_HARDEN=1 S3 native-build --entry test/fixtures/compiler/process_capture_owned_block/main.spl -o build/lane1/pc.exe`
returned rc=1 after 570 s (peak tree 2830 MB). The output had 14 MIR lowering errors of this form:
`field '<f>' on erased generic value '<T>': no record identity could be inferred at this call site`. The types were:

- `OwnedProcessReceipt.lease`, in `src/lib/nogc_sync_mut/io/process_op*`
- `ProcessObservationCleanupFrozenReceiptV4.packet`
- `ExternalText` and `ExternalChar`, in `src/lib/common/encoding/external_text.spl`

No binary was produced, so `pc.exe` was not run and the native-all archive was never reached. This is the same
class as `doc/08_tracking/bug/db/2026-12-22_stage3_mir_erased_generic_record_identity_divergence.sdn`. All blockers stay.

## 5. compatibility_aliases_retained_unreachable_targets_2026-07-19: FAIL receipt (Windows half)

Part (a) was run with its outputs under `build/lane1/`:

`SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_DUMP_STUBS=build/lane1/stubs.txt LINK=-map:$(cygpath -am build/lane1/alias.map) <seed> native-build --source src/lib --source test/fixtures --entry-closure --entry test/fixtures/repro/vpclean_ci/compat_alias_main.spl -o build/lane1/alias.exe`

- Result: rc=1 in 9 s.
- No "Generating compatibility aliases" line was printed, and no `stubs.txt`, `alias.map` or `alias.exe` was produced.
- `lld-link` reported both `compat_alias_lib__compat_alias_dead_target` and `compat_alias_lib__compat_alias_live_target` as undefined.
- So the Dec-10 seed generated no aliases on Windows, which happens before the dead-target question (log line 19).

Part (b), `sh scripts/check/check-windows-coff-compat-alias-gc.shs`, returned PASS rc=0: 6 checks, members=129.
The criterion needs both parts, so a fail receipt was added. The Windows and macOS blockers stay.
