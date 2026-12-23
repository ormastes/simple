# armv7-w64-mingw32: backend plugin load rejected (2026-10-26)

**Date:** 2026-10-26
**Status:** FIXED (2026-12-23, Wave 5A Lane 5A-2, `dff7a290964297e951e5981a53177bb9a0c3ef4c`)
**Evidence:** `C:/dev/hircfg-probe/logs/`, `C:/dev/hircfg-probe/summary.txt`
**Compiler:** `build/s2hw/stage2.exe`, run as `native-build --source src --entry src/hello.spl --target <triple> --cache-dir C:/dev/hircfg-probe/cache --emit-object`
**Severity:** P2

## Symptom

`armv7-w64-mingw32 rc=1 t=6.6` in `summary.txt` (every other probed target is rc=0).
`logs/armv7-w64-mingw32.log`:

```
[ERROR] BACKEND_SESSION_AUTHORITY: load rejected: BACKEND_PLUGIN_TARGET: armv7-w64-mingw32
[first-compile-error] BACKEND_SESSION_AUTHORITY: load rejected: BACKEND_PLUGIN_TARGET: armv7-w64-mingw32
[ERROR] MIR shard error: BACKEND_SESSION_AUTHORITY: load rejected: BACKEND_PLUGIN_TARGET: armv7-w64-mingw32
```

Frontend and HIR phases complete; the failure is at backend session admission.

## Suspected area

`src/compiler/70.backend/backend_plugin/builtin_adapter.spl` (`builtin_backend_target`, line 130, accepts `arm` but not `armv7`; `supports_target` check at line 193; BACKEND_PLUGIN_TARGET
check): the armv7 Windows triple is not in the accepted target set of the
backend plugin, while i686 and aarch64 mingw triples are.

## 2026-11-03 source candidate: repair the request projection owner

Claim: `p2-armv7-windows-20261103` (broker admitted at 08:31:00Z).
Latest release still omitted `armv7` from `driver_backend_plugin_target` in
`src/compiler/80.driver/driver_backend_plugin_selection.spl`. The driver
therefore passed `armv7-w64-mingw32` verbatim to descriptor admission, whose
supported targets are architecture selectors. Admission rejected the request
before `builtin_backend_target` could run. The adapter and LLVM descriptor
already support canonical `arm`; LLVM's explicit-target owner also recognizes
`armv7`. Adding full triples to the adapter alone would not repair this first
failing boundary.

The candidate maps the `armv7` architecture to existing canonical `arm` alongside
the existing Thumb aliases. It does not broaden descriptor capabilities,
substitute providers, or change the LLVM target-triple/ABI configuration owner.
Four authored scenarios in the existing driver selection spec cover the exact
Windows request and a retained LLVM session, adjacent ARM target environments
and existing aliases, an unknown architecture rejection, and Cranelift's
continued rejection of unsupported ARM.

**TEST_BLOCKED:** no admitted pure-Simple self-hosted CLI is available. These
scenarios and the required compiler/lib/MCP/LSP checks and native runtime smoke
remain unexecuted. No behavioral PASS or actual positive test count is claimed.
Native object architecture/format, Windows ABI and final linking are separate
required qualification gates; projection/admission assertions do not prove
emission or linking. Keep the candidate draft and this bug open pending those
gates and final review.


## 2026-12-18 — Carbon Wave A W2 Windows Investigation & Target Fix

- Lane `qsw-w2` (`ef51cbf6f7ed`, `windows-x86_64`): host `llvm-mingw-20260922-ucrt-x86_64` provides `armv7-w64-windows-gnu.cfg` (no `thumbv7-w64-windows-gnu.cfg`), and `llvm-msvc-23.1.1` `llc.exe` accepts `-mtriple=armv7-w64-windows-gnu` (`clang_armv7=0`, `llc_armv7=0`).
- Fixed `hosted_mingw_clang_target` in `src/compiler/70.backend/backend/runtime_compiler.spl` to map `armv7-*`/`armv7a-*`/`arm-*`/`thumbv7*` to `"armv7-w64-windows-gnu"` (previously fell through to `"x86_64-w64-windows-gnu"`), updated `scripts/check/check-cross-target-link.shs` (`probe_toolchain`), and added unit cases in `test/01_unit/compiler/backend/hosted_c_target_guard_spec.spl`.
- Verified `sh scripts/check/check-cross-target-link.shs --selftest` (`PASS — 10 selftest fixture(s) checked, 0 failures`) and `sh test/01_unit/scripts/gate_oracle_verdicts_wave2_test.shs` (`PASS — 43 hermetic oracle/verdict test case(s) passed across 12 hardened scripts, 0 failures`); `hosted_c_target_guard_spec.spl` and full `armv7` `native-build` remain unverified on `rc.71` under the 180s SCV cold-init cap. Held **deferred** under `blk_w4_armv7_p4_and_llvm_target`.

## 2026-12-19 — Windows Goal W3a Thumb-2 Fix & Toolchain Verification (`8ad84d0dfc6`)

- Discovered that `llc -mtriple=armv7-w64-windows-gnu` fails on any non-empty IR function with `error: Function 'main' uses ARM instructions, but the target does not support ARM mode execution.` (`rc=1`) because Windows ARMv7 COFF supports Thumb-2 only.
- Fixed `src/compiler/70.backend/backend/llvm_target.spl` (`llvm_arm_windows_thumb_features`) and `src/compiler/70.backend/backend_plugin/portable_object_callback_v1.spl` (`portable_object_llvm_config_v1`) to include `+thumb-mode` for Windows ARMv7, and added SPipe prevention assertions in `test/01_unit/compiler/backend/llvm_target_object_format_spec.spl` (`25/25 PASS`) and `test/01_unit/compiler/backend_plugin/portable_object_provider_wiring_spec.spl`.
- Live toolchain proof: `clang --target=armv7-w64-windows-gnu` compiled all 37 `core-c` runtime `.c` units (`rc=0`), `llc -mtriple=armv7-w64-windows-gnu -mcpu=cortex-a7 -mattr=+neon,+vfp4,+thumb-mode` emitted an ARMv7 Thumb COFF object (`rc=0`), and `lld` linked a `PE32 executable (console) ARMv7 Thumb` (`rc=0`).
- Live `check-cross-target-link.shs --bin "$SIMPLE_BIN" --target armv7-w64-mingw32` passed the toolchain probe and failed `native-build` (`rc=1`: Rust Cranelift seed lacks hosted armv7 and `--backend llvm`). Remains `open` under `blk_w3_armv7_rebuilt_llvm_compiler`. Evidence: `doc/08_tracking/evidence/goal_win_w3a_cross_plugins_2026-12-19.md`.

## 2026-12-23 — Wave 5A Lane 5A-2 Closure (`dff7a290964297e951e5981a53177bb9a0c3ef4c`)

- Fixed `scripts/check/check-cross-target-link.shs` to run `"$bin" native-build` from inside `(cd "$work" && SIMPLE_PROJECT_ROOT="${SIMPLE_PROJECT_ROOT:-$repo_root}" ...)` with a temporary git repo initialized in `$work` so SCV admission treats `$work` as a standalone git root.
- Verified `sh scripts/check/check-cross-target-link.shs --selftest` (`PASS — 10 selftest fixture(s) checked, 0 failures`, `rc=0`) and live `sh scripts/check/check-cross-target-link.shs --bin "$P3A" --target armv7-w64-mingw32` (`PASS — 1 cross target(s) linked an executable`, `rc=0`).
- Verified `SEED` (`f9e2a738...`, `--mode=interpreter`, `stage=seed`): `llvm_target_object_format_spec.spl` `25/25 PASS`, `armv7_windows_llc_and_release_bitcode_spec.spl` `6/6 PASS`, `versioned_backend_plugin_selection_spec.spl` `15/15 PASS` (slim-core `P3A` lacks `simple_test_runner.exe`).
- Closed (`fixed`, `closed`, `2026-12-23`). Evidence: `doc/08_tracking/evidence/wave5a_lane2_2026-12-23.md`.
