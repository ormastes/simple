# Lane 6 — Cranelift f32 Native Probe & CheckResult Verification (2026-12-22)

- **Branch:** `work/goal-easy-f32-native-close-20261222`
- **Base commit:** `351bd663b0b347f6f3f6a3f826a2c9adffab923f` (`origin/release/1.0.0`)
- **Host:** `windows-x86_64`
- **Heavy compile slot:** Reserved by active `W2-2` (`PID 6736`); no Rust seed rebuild or full-compiler build was performed in this lane.

## Summary

| Bug ID | Severity | Prior Status | New Status | Verdict |
|---|---|---|---|---|
| `BUG-CRANELIFT-F32-ENUM-PAYLOAD-ZERO-20261210` | P2 | `verification_pending` | **`verification_pending`** | Source fix present in `lowering_stmt.rs`, but available Windows seed (`3643a5c5...`, 2026-12-10) is pre-fix (`jit=0.0 0.0`, `tail_match 2/4`, `merge_shapes 3/6`, `parity 5/6`) and `compile --native --backend=cranelift` fails to link (`undefined symbol: __declspec(dllimport)` with VS `lld`). |
| `p1_qualified_check_result_constructor_selects_lean_owner_2026_11_30` | P2 | `verification_pending` | **`verification_pending`** | All 3 specs PASS (`3/3`, `3/3`, `11/11`), but `src/compiler/90.tools/verify/checker.spl:68` still retains the `ProofCheckResult` workaround (both `tool_checker_spec.spl` files test `checker.ProofCheckResult`, not `checker.CheckResult`) and P1 native verification remains explicitly pending per `wave-d2` log line 4. |

## Binaries Inspected

| Path | Build / Version | SHA-256 | Result |
|---|---|---|---|
| `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe` | `Simple Language v1.0.0-rc.1`, `build-commit: 3643a5c531ad38988479da82b235f8fcdf310e7d` (`2026-12-10T02:04:44Z`) | `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273` | Runnable; **pre-fix** for `BUG-CRANELIFT-F32-ENUM-PAYLOAD-ZERO-20261210` (predates 2026-12-11 PR `#16155` and 2026-12-12 restore). |
| `C:/dev/simple/bin/release/bootstrap-rc-1.0.0-rc.76/simple.exe` | `simple-bootstrap 1.0.0-rc.1` (`2026-12-15T05:44:10Z`) | `63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234` | Rejects `run` (`error: unknown command 'run'`) and `compile --backend=cranelift` (`error: bootstrap compile supports --format=smf only`). |
| `C:/dev/wt-goal-w2-bootstrap/build/bootstrap/pinned-src/pinned-e645221d6c30/src/compiler_rust/target/bootstrap/simple.exe` | Commit `e645221d6c30` (`2026-12-19T04:36:56Z`) | `afc571a882a804ccb8ee3f49d279a8d29731edbf9faaf4984dfd129e14bfd746` | Exits immediately with `-1073741511` (`0xC0000139`, `STATUS_ENTRYPOINT_NOT_FOUND`). |
| `C:/dev/wt-goal-w2-bootstrap/build/phased-selfhost/phase2/simple.exe` | `2026-12-19T15:15:39Z` | `11d6765ab9318ccfa0fc4f8e989cf51d6caf9d8072761530c2108e7aa2373b18` | Exits immediately with `-1073741511` (`0xC0000139`, `STATUS_ENTRYPOINT_NOT_FOUND`). |

## 1. `BUG-CRANELIFT-F32-ENUM-PAYLOAD-ZERO-20261210`

### Source Check (`351bd663b0b347f6f3f6a3f826a2c9adffab923f`)

`src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs` contains the restored fix:
- `if_merge_combine_arm_tys` at lines `46`, `73`, `93`
- `if_merge_local_ty` at lines `90`, `2427`
- `if_merge_int_arm_to_float` at lines `2471`, `2502`, `6121`

### Unit & Parity Specs on `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`

| Spec | Verdict | Notes |
|---|---|---|
| `test/01_unit/compiler/95.interp/interpreter/f32_enum_payload_tail_match_jit_spec.spl` | `executed=4 passed=2 failed=2` (`EXIT=1`) | `returns the f32 payload binding from a tail match`: `Expected 0 to equal 1.25`; `returns the f64 literal arm of the same tail match as f32`: `Expected 0 to equal 0.5`. |
| `test/01_unit/compiler/95.interp/interpreter/f32_payload_merge_shapes_jit_spec.spl` | `executed=6 passed=3 failed=3` (`EXIT=1`) | Multi-field variant `Expected 0 to equal 3.5 / 0.25 / 0.75`; tail if `Expected 0 to equal 1.75 / 2.5`; 3-arm tail match `Expected 0 to equal 2.75 / 0.5 / 1.25`. |
| `test/01_unit/compiler/95.interp/interpreter/float_backend_parity_spec.spl` | `executed=6 passed=5 failed=1` (`EXIT=1`) | `prints identical boolean results under both execution modes`: `expected true`. |

### Standalone `f32` Enum Payload Probe (Temp Dir, Cleaned Up)

```simple
enum E:
    A(f32)
    B
fn pay(e: E) -> f32:
    match e:
        E.A(v): v
        E.B: 0.5
fn main():
    val g: f32 = 1.25
    print "{pay(E.A(g))} {pay(E.B)}"
main()
```

- `SIMPLE_EXECUTION_MODE=interpreter simple.exe run probe.spl`: `1.25 0.5` (`EXIT=0`)
- `SIMPLE_EXECUTION_MODE=jit simple.exe run probe.spl`: `0.0 0.0` (`EXIT=0`)
- `simple.exe compile probe.spl --backend=cranelift -o probe_seed_cl.exe` (without `--native`): emits non-PE file (`The specified executable is not a valid application for this OS platform`).
- `simple.exe compile probe.spl --native --backend=cranelift -o probe_native.exe` (default `PATH`): `native-build: creating core-C archive: core-C command "llvm-ar" ... failed: exit code: 0xc0000135` and `error: codegen: no suitable linker found (tried mold, lld, ld)` (`COMPILE_EXIT=1`).
- `simple.exe compile probe.spl --native --backend=cranelift --linker=lld -o probe_native.exe` (with `C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Tools\Llvm\x64\bin` prepended to `PATH`): `error: codegen: undefined symbol: __declspec(dllimport)` (`COMPILE_EXIT=1`).

### Disposition

Kept **`verification_pending`** honestly with no `fail` receipts added (the tested Windows seed is pre-fix, and Cranelift native linking failed on Windows). To close this bug, run the Cranelift native probe on a **tip-rebuilt** host seed (or pure-Simple compiler) once the heavy compile slot is free and Windows `--native` linking succeeds (or on Linux where Cranelift native linking works).

## 2. `p1_qualified_check_result_constructor_selects_lean_owner_2026_11_30`

### Specs on `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`

| Spec | Verdict |
|---|---|
| `test/01_unit/compiler/interpreter/qualified_namespace_struct_owner_spec.spl` | `executed=3 passed=3 failed=0` (`EXIT=0`) |
| `test/01_unit/compiler/verification/tool_checker_spec.spl` | `executed=3 passed=3 failed=0` (`EXIT=0`) |
| `test/00_formal_verification/compiler/tool_checker_spec.spl` | `executed=11 passed=11 failed=0` (`EXIT=0`) |

### Workaround & Native Status Check

- `src/compiler/90.tools/verify/checker.spl:68` still defines `struct ProofCheckResult:` with the explicit comment referencing the bare-name `CheckResult` collision.
- `test/01_unit/compiler/verification/tool_checker_spec.spl:58` and `test/00_formal_verification/compiler/tool_checker_spec.spl:142` both exercise `checker.ProofCheckResult(file_results: [ok, bad]).summary()`, not `checker.CheckResult(...)`.
- `qualified_namespace_struct_owner_spec.spl` checks the pure-Simple core interpreter namespace tables (`struct_resolve_module_member_for_caller`), not the Rust seed runtime path.
- `bug_investigation_logs` line 4 (`wave-d2`, 2026-12-21) explicitly holds closure pending retiring `ProofCheckResult`, seed deploy, and P1 native verification.

### Disposition

Kept **`verification_pending`** honestly. No new acceptance receipt was added (existing `rcpt_win_cargo_and_spec_20261218`, `rcpt_d2_qc_cargo_20261221`, and `rcpt_d2_qc_specs_20261221` already cover a newer tip-rebuilt seed).
