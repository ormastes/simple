# Cross-target link has no runtime/entry for non-host targets (2026-10-26)

**Date:** 2026-10-26
**Status:** open
**Evidence:** `C:/dev/hircfg-probe/logs/`, `C:/dev/hircfg-probe/summary.txt`
**Compiler:** `build/s2hw/stage2.exe`, run as `native-build --source src --entry src/hello.spl --target <triple> --cache-dir C:/dev/hircfg-probe/cache --emit-object`
**Severity:** P2

## Symptom

`logs/i686-w64-mingw32.link.log`:

```
worker error: error: LLVM native linking failed: host C runtime/entry compilation unsupported: target 'i686-w64-mingw32' on host 'x86_64-windows'
error: LLVM native linking failed: host C runtime/entry compilation unsupported: target 'i686-w64-mingw32' on host 'x86_64-windows'
```

A manual llvm-mingw link of the emitted i686 `.o` fails with undefined
`_rt_string_new_literal` and other runtime symbols (reported by the
coordinator; not captured in the logs directory). There is no runtime
compiled/provided per cross target, so only the host-matching target can link.

## Not a bug (recorded to avoid re-triage)

The x86_64-msvc `rt_transient_array_scope_state_v1` undefined-symbol failure
was a stale runtime copy. The symbol is defined at
`src/runtime/runtime_native.c:1866` on release/1.0.0.

## Suspected area

`src/compiler/70.backend/backend/llvm_native_link_orchestrator.spl` (host C
runtime/entry compilation gate). Cross targets need a target-triple-driven
runtime build (clang/lld only; never GCC).

## Verification

Verification: `sh scripts/check/check-cross-target-link.shs --bin build/s2hw/stage2.exe --target i686-w64-mingw32` (substitute the current Stage 2/3 compiler; repeat `--target` for more triples).
FAILS on `host C runtime/entry compilation unsupported`, a non-zero native-build, or no executable; PASS = every cross target links a hello world. Self-test: `sh scripts/check/check-cross-target-link.shs --selftest`.


## 2026-12-18 — Carbon Wave A W2 Windows Probe & Verification

- Lane `qsw-w2` (`ef51cbf6f7ed`, `windows-x86_64`) updated `scripts/check/check-cross-target-link.shs` (`probe_toolchain` maps `armv7-w64-mingw32` to `armv7-w64-windows-gnu` matching `llvm-mingw` `.cfg`) and `hosted_mingw_clang_target` in `src/compiler/70.backend/backend/runtime_compiler.spl`.
- Verified `sh scripts/check/check-cross-target-link.shs --selftest` (`PASS — 10 selftest fixture(s) checked, 0 failures`), `sh test/01_unit/scripts/gate_oracle_verdicts_wave2_test.shs` (`PASS — 43 hermetic oracle/verdict test case(s) passed across 12 hardened scripts, 0 failures`), and `clang`/`llc` `armv7-w64-windows-gnu` probes (`clang_armv7=0`, `llc_armv7=0`).
- Held **deferred** awaiting rebuilt Stage-4 compiler and cross-target runtime bundles.

## 2026-12-19 — Windows Goal W3a Live Cross-Toolchain Verification (`8ad84d0dfc6`)

- Re-verified `sh scripts/check/check-cross-target-link.shs --selftest` (`PASS — 10 selftest fixture(s) checked, 0 failures`), `hosted_c_target_guard_spec.spl` (`26/26 PASS`), and `llvm_target_object_format_spec.spl` (`25/25 PASS`).
- Live toolchain proof: `clang --target=i686-w64-windows-gnu` compiled all 37 `core-c` runtime `.c` units (`rc=0`), `llc -mtriple=i686-w64-windows-gnu` emitted an Intel 80386 COFF object (`rc=0`), and `lld` linked a `PE32 executable (console) Intel 80386` (`rc=0`).
- Live `check-cross-target-link.shs --bin "$SIMPLE_BIN" --target i686-w64-mingw32` passed the toolchain probe and failed `native-build` (`rc=1`: Rust Cranelift seed rejects `i686-w64-mingw32` and lacks `--backend llvm`; `rc.76` stalled in SCV cold-init at `65000/110138`). Remains `open` under `blk_w3_i686_rebuilt_llvm_compiler`. Evidence: `doc/08_tracking/evidence/goal_win_w3a_cross_plugins_2026-12-19.md`.
