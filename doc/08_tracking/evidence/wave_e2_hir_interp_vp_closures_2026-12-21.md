# Wave E2: HIR / Interpreter / Generic Future VP Verification & Closure (2026-12-21)

- **Lane:** Wave E2 (`work/rel100-carbon-wave-e2-hir-vp-20261221`)
- **Base commit (`E_BASE`):** `33830126f46bca03c42c22ff38d9a3f9bab297e7`
- **Host / Environment:** `linux_aarch64` (`Linux aarch64`)
- **Shared tip Rust seed:** `<cargo-target>/bootstrap/simple` (`sha256: b85c5cfd21cb5af6d010806dcedfbfe85bd34b2d4868b7bc4d04e74952c36d6e`)
- **Scratch directory:** `<scratch>`
- **Phase 0 Cargo results (reused, `cargo` not re-run in E2):**
  - `cargo test -p simple-compiler --lib -- compilability::tests`: `32 passed; 0 failed`
  - `cargo test -p simple-compiler --lib -- import_alias_beats_colliding_global_fn_return_type`: `1 passed; 0 failed`
  - `array_element_mismatch`: matched `0` tests (no Cargo receipt fabricated)

## Dispositions

| Bug ID | Prior Status | New Status | Key Verification |
|---|---|---|---|
| `seed_interp_call_root_shared_write_dropped_2026-11-07` | `verification_pending` | **`closed`** (`fixed`) | `call_root_shared_write_spec.spl` `4/4 PASS`; new `call_root_shared_write_prevention_spec.spl` `3/3 PASS` |
| `u8_array_into_word_array_unchecked_slots_2026-11-28` | `verification_pending` | **`closed`** (`fixed`) | `text_bytes_word_array_slot_spec.spl` `2/2 PASS`; `text_bytes_word_array_slot_prevention_spec.spl` `2/2 PASS`; `seed_u8_word_array_residual_shapes_spec.spl` `6/6 PASS` |
| `native_generic_future_await_refused_2026-11-29` | `verification_pending` | **`verification_pending`** (held) | Cargo `compilability::tests` `32/32`; interp `3/3`, `14/14`, `5/5`; native AOT probes PASS (Exit criteria 1 & 2); Exit criterion 3 unmet in seed-only lane |
| `seed_import_alias_resolves_to_colliding_global_fn_2026-11-27` | `verification_pending` | **`closed`** (`fixed`) | Cargo `1/1`; interp `2/2`, `3/3`; strict JIT probes `backend=jit` `RC=0` (3/3); negative `E1003` control `RC=1`; native AOT `RC=0` |

## Per-Bug Evidence

### 1. `seed_interp_call_root_shared_write_dropped_2026-11-07` (`closed`)

- **Classification:** `configuration_specific`, `interpreter.eval`, `verification`, `reviewed`
- **Scope selectors:** `primary`: `toolchain=rust_seed`, `execution=interpreter`
- **Commands (`systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- timeout -k 5 180`):**
  - `SIMPLE_LIB=src SIMPLE_BIN=<cargo-target>/bootstrap/simple SIMPLE_BINARY=<cargo-target>/bootstrap/simple <cargo-target>/bootstrap/simple test --no-db --mode=interpreter test/01_unit/language/call_root_shared_write_spec.spl`
    - `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`)
  - `SIMPLE_LIB=src SIMPLE_BIN=<cargo-target>/bootstrap/simple SIMPLE_BINARY=<cargo-target>/bootstrap/simple <cargo-target>/bootstrap/simple test --no-db --mode=interpreter test/01_unit/language/call_root_shared_write_prevention_spec.spl`
    - `outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0` (`RC=0`)
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/language/call_root_shared_write_spec.spl`
  - `prevention=test/01_unit/language/call_root_shared_write_prevention_spec.spl`
- **Note:** Confirms the seed interpreter refuses shared call-root writes loudly (`plain`, `compound`, `nested`) while accepting fresh unshared roots. Full write-through remains a separate array-model divergence documented in the bug `.md`.

### 2. `u8_array_into_word_array_unchecked_slots_2026-11-28` (`closed`)

- **Classification:** `configuration_specific`, `toolchain.bootstrap_seed`, `verification`, `reviewed`
- **Scope selectors:** `primary`: `stage=seed`
- **Commands (with `SIMPLE_SEED_CLOSURE_BIN` and `SIMPLE_U8_RESID_SEED_BIN` pointing at `<cargo-target>/bootstrap/simple`):**
  - Note: Running without those env vars skipped all examples (`skipped=2/2`, `skipped=2/2`, `skipped=6/6`) because the specs default to `src/compiler_rust/target/bootstrap/simple`. Re-run with both env vars set to the tip seed:
  - `test/01_unit/compiler/hir/text_bytes_word_array_slot_spec.spl`: `executed=2 passed=2 failed=0 skipped=0` (`RC=0`)
  - `test/01_unit/compiler/hir/text_bytes_word_array_slot_prevention_spec.spl`: `executed=2 passed=2 failed=0 skipped=0` (`RC=0`)
  - `test/01_unit/compiler/seed_u8_word_array_residual_shapes_spec.spl`: `executed=6 passed=6 failed=0 skipped=0` (`RC=0`)
- **Cargo note:** No Cargo receipt recorded (`array_element_mismatch` matched `0` tests in Phase 0; the Rust unit tests in `src/compiler_rust/compiler/src/hir/lower/tests/function_tests.rs:536-700` are named `u8_array_rejected_in_*`, not `array_element_mismatch`).
- **Sibling-spec scope note:** The three executed `.spl` specs are sibling-bug specs covering the E1003 `[u8]`-into-word-array rule (`seed_text_bytes_typed_i64_not_u8_2026-12-19` for `text_bytes_word_array_slot_spec.spl` and `text_bytes_word_array_slot_prevention_spec.spl`, and `u8_array_into_word_array_residual_shapes_2026-11-28` for `seed_u8_word_array_residual_shapes_spec.spl`).
- **Claim note:** Prior `bug_fix_claims` row (`fable-u8-word-slots-20261128`) was already terminal `done`.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/hir/text_bytes_word_array_slot_spec.spl`
  - `prevention=test/01_unit/compiler/hir/text_bytes_word_array_slot_prevention_spec.spl`

### 3. `native_generic_future_await_refused_2026-11-29` (`verification_pending` — held honestly)

- **Classification:** `configuration_specific`, `toolchain.bootstrap_seed`, `verification`, `reviewed`
- **Scope selectors (group-pure):**
  - `primary`: `stage=seed`, `execution=native`
  - `seed_interp`: `toolchain=rust_seed`, `execution=interpreter`, `stage=seed`
  - `rust_cargo_test`: `toolchain=rust_seed`, `execution=rust_cargo_test`, `stage=seed`
  - `stage2_native`: `stage=stage2`, `execution=native` (criterion `crit_native_stage2_ab_parity`, no receipt yet — Exit criterion 3 unmet)
- **Passing receipts:**
  - `rust_cargo_test`: Phase 0 `compilability::tests` `32 passed; 0 failed`
  - `seed_interp`:
    - `test/01_unit/compiler/driver/native_generic_future_await_prevention_spec.spl`: `3/3 PASS` (`RC=0`)
    - `test/01_unit/compiler/driver/stage_async_v1_spec.spl`: `14/14 PASS` (`RC=0`)
    - `test/01_unit/compiler/driver/driver_stage_async_v1_spec.spl`: `5/5 PASS` (`RC=0`)
  - `primary` (`native`):
    - `<scratch>/future_value_probe.spl` (`Future<i64>.from_value(41).poll()`): `BUILD_RC=0` (`3436344` bytes), stdout `ready=41`, `RUN_RC=30` (Exit criterion 2: PASS)
    - `<scratch>/await_local_probe.spl` (local `await_polls<T>`/`await_now<T>` over `std.async.future.Future`, `SIMPLE_STAGE_FUTURES=1 SIMPLE_STAGE_FUTURES_NATIVE_VERIFY=1`): `BUILD_RC=0` (`3436472` bytes), stdout `direct=41 awaited=41`, `RUN_RC=0` (Exit criterion 1: PASS)
- **Observed failure / unmet exit condition:**
  - `<scratch>/await_probe.spl` (importing `compiler.driver.cache.stage_async_v1.await_now`): `BUILD_RC=1` (`E1034: cannot resolve import: module path segment 'compiler' not found` when compiled from outside the repo root).
  - Exit criterion 3 from `doc/08_tracking/bug/native_generic_future_await_refused_2026-11-29.md` requires running a **natively built pure-Simple compiler** with `SIMPLE_STAGE_FUTURES=1 SIMPLE_STAGE_FUTURES_NATIVE_VERIFY=1` vs `SIMPLE_STAGE_FUTURES=0` across the three driver seams and verifying equal parse/check-mode results (then removing `StageAwaitLaneV1`). Not executable in this seed-only lane; kept at `verification_pending`.

### 4. `seed_import_alias_resolves_to_colliding_global_fn_2026-11-27` (`closed`)

- **Classification:** `configuration_specific`, `toolchain.bootstrap_seed`, `verification`, `reviewed`
- **Scope selectors (group-pure):**
  - `primary`: `toolchain=rust_seed`, `execution=interpreter`, `stage=seed`
  - `rust_cargo_test`: `toolchain=rust_seed`, `execution=rust_cargo_test`, `stage=seed`
  - `seed_jit`: `execution=jit`, `backend=cranelift`, `stage=seed`
  - `seed_native`: `toolchain=rust_seed`, `execution=native`, `stage=seed`
- **Passing receipts:**
  - `rust_cargo_test`: Phase 0 `import_alias_beats_colliding_global_fn_return_type` `1 passed; 0 failed`
  - `primary` (`interpreter`):
    - `test/01_unit/lib/nogc_sync_mut/websocket/ws_handshake_alias_collision_repro_spec.spl`: `2/2 PASS` (`RC=0`)
    - `test/01_unit/lib/nogc_sync_mut/websocket/ws_handshake_alias_collision_prevention_spec.spl`: `3/3 PASS` (`RC=0`)
  - `seed_jit` (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1 SIMPLE_JIT_THRESHOLD=0 --mode=jit`, verified via `rt_is_jit_runtime()` -> `backend=jit`):
    - `<scratch>/alias_collision_jit_probe.spl`: `backend=jit`, `len=2 p0=97 p1=98 sum=97098`, `len2=2 q0=88 q1=89`, `RC=0`
    - `<scratch>/alias_collision_both_jit_probe.spl` (dual-import with `std.common.base_encoding.{text_to_bytes as base_text_to_bytes}`): `backend=jit`, `len=2 p0=97 p1=98 sum=97098 blen=2 b0=97`, `RC=0`
    - `<scratch>/alias_sync_jit_probe.spl` (`std.nogc_sync_mut.websocket.handshake` alias): `backend=jit`, `len=2 p0=97 p1=98 sum=97098`, `RC=0`
  - Negative controls:
    - `<scratch>/alias_collision_strict_e1003_check.spl` (passing `base_text_to_bytes("ab")` to `[i64]` param): rejected with `error[E1003]` (`RC=1`)
    - `<scratch>/alias_script_jit_probe.spl` (no `fn main()`): rejected with `SIMPLE_JIT_STRICT: jit-bail:no-main-fn` (`RC=1`), confirming strict JIT mode was active
  - `seed_native`: `<scratch>/alias_collision_probe.spl` (`--native`): `BUILD_RC=0` (`3438584` bytes), stdout `len=2 p0=97 p1=98 sum=97098` / `len2=2 q0=88 q1=89`, `RUN_RC=0`
- **Observation on prior 2026-12-15 failure:**
  - `unresolved external symbol ws_handshake_text_to_bytes` no longer reproduces on the tip Rust seed under `simple run --mode=jit`. Running `simple test --mode=jit` with `SIMPLE_JIT_STRICT=1` fails inside the test runner itself on unrelated symbols (`dispatch_frozen_worker`, `qualify_trace_parent_in`).
- **Claim note:** Appended terminal `done` row to `bug_fix_claims` closing `claude-rel100-planfix-20261215`'s `waiting_verify` claim.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/lib/nogc_sync_mut/websocket/ws_handshake_alias_collision_repro_spec.spl`
  - `prevention=test/01_unit/lib/nogc_sync_mut/websocket/ws_handshake_alias_collision_prevention_spec.spl`
