# Wave E1 — JIT/Cranelift Verification-Pending Closure Evidence (2026-12-21)

- **Branch:** `work/rel100-carbon-wave-e1-jit-vp-20261221`
- **Base commit (`E_BASE`):** `33830126f46bca03c42c22ff38d9a3f9bab297e7`
- **Host:** `Linux aarch64`
- **Tip-rebuilt Rust seed binary:** `<cargo-target>/bootstrap/simple`
- **Tip seed SHA-256:** `b85c5cfd21cb5af6d010806dcedfbfe85bd34b2d4868b7bc4d04e74952c36d6e`
- **Scratch directory:** `<scratch>/e1`
- **Memory cap:** `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- timeout -k 5 180`

## Summary

| Bug ID | Severity | Prior Status | New Status | Key Verification |
|---|---|---|---|---|
| `BUG-ERASED-RECEIVER-COLLECTION-METHOD-GAPS-20261209` | P1 | `verification_pending` | **`closed`** | Phase 0 Cargo `erased_receiver_owner_dispatch` 10/10 PASS; all 4 documented live cases strict JIT (`jit=true`) == interpreter (`jit=false`); `text_method_erased_receiver_parity_spec.spl` 27/27 PASS + `erased_receiver_index_of_bind_spec.spl` 3/3 PASS |
| `BUG-CRANELIFT-F32-ENUM-PAYLOAD-ZERO-20261210` | P2 | `verification_pending` | **`verification_pending`** | Cranelift JIT PASS: live strict JIT (`jit=true`) == interpreter (`jit=false`): `1.25 0.5`; `f32_enum_payload_tail_match_jit_spec.spl` 4/4 PASS (strict JIT); `f32_payload_merge_shapes_jit_spec.spl` 6/6 PASS (strict JIT); `float_backend_parity_spec.spl` 6/6 PASS. **Cranelift native lane still unverified** (held open in db log 2) |
| `seed_jit_erased_float_arg_heap_box_per_call_never_released_2026-11-27` | P2 | `verification_pending` | **`verification_pending`** | Phase 0 Cargo `float_release_fresh` 1/1 PASS + `erased_float_arg_release` 5/5 PASS; live strict JIT RSS flat O(1) (200k iters: 23736 KiB / 0.11s; 2M iters: 23672 KiB / 0.66s); repro spec 1/1 PASS (interp + strict JIT); **open items:** stale prevention spec `erased_float_arg_release_prevention_spec.spl` 1/2 FAIL (`box_args_for_any_params_tracking_floats` renamed to `box_args_for_any_params_with_options`), Stage-2/3 native verification, and 2026-12-13 Windows `f64?` conditional Enum allocation growth |

## Phase 0 Cargo Test Receipts (Pre-verified at Tip, Not Re-run)

- `cargo test -p simple-compiler --lib -- erased_receiver_owner_dispatch`: **10 passed; 0 failed**
- `cargo test -p simple-runtime --lib -- float_release_fresh`: **1 passed; 0 failed**
- `cargo test -p simple-compiler --test erased_float_arg_release`: **5 passed; 0 failed**

## 1. `BUG-ERASED-RECEIVER-COLLECTION-METHOD-GAPS-20261209` (`closed`)

### Live Strict Cranelift JIT vs Interpreter Probes (`<scratch>/e1/`)

- `<scratch>/e1/bug1_case1_noclass.spl` (Case 1 with no class in module, `sum_get([1,2,3,4,5,6,7,8], 16)`):
  - Interpreter (`SIMPLE_EXECUTION_MODE=interpreter --mode=interpreter`): `jit=false`, `arr=72` (RC=0)
  - Strict Cranelift JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_THRESHOLD=0 SIMPLE_JIT_STRICT=1`): `jit=true`, `arr=72` (RC=0)
- `<scratch>/e1/bug1_erased_collection.spl` (Cases 1–4: erased array `sum_get`, class `BoolFinder.contains`/`find -> i64`, trait `Gettable` + erased array, class `TextGetter.get -> text`):
  - Interpreter: `c1=72`, `c2=true,false,77,-1,true`, `c3=20,105`, `c4=item:7` (RC=0)
  - Strict Cranelift JIT: `c1=72`, `c2=true,false,77,-1,true`, `c3=20,105`, `c4=item:7` (RC=0)
- `<scratch>/e1/bug1_case234_diffret.spl` (Cases 2–4 with disagreeing return types: `BoolFinder.find -> bool` vs text builtin `find -> i64`, trait `Gettable.get -> i64` + array, `TextGetter.get -> text`):
  - Interpreter: `jit=false`, `c2_cls=true,false,true,false`, `c2_col=true,6`, `c3=20,105`, `c4=item:7` (RC=0)
  - Strict Cranelift JIT: `jit=true`, `c2_cls=true,false,true,false`, `c2_col=true,6`, `c3=20,105`, `c4=item:7` (RC=0)

*(Note: an intermediate probe mistakenly called `[10, 42, 30].find(42)` with a non-lambda argument, which the interpreter rejected with `error: semantic: find expects lambda argument`; replacing with `"hello world".find("world")` verified exact parity across both lanes.)*

### SSpec Results on Tip Seed (`SIMPLE_LIB=src`)

| Spec | Mode / Env | Result | RC |
|---|---|---|---|
| `test/01_unit/compiler/mir/text_method_erased_receiver_parity_spec.spl` | `--no-db --mode=interpreter` | **27/27 PASS** | 0 |
| `test/01_unit/compiler/codegen/erased_receiver_index_of_bind_spec.spl` | `--no-db --mode=interpreter`, `SIMPLE_SPEC_COMPILER=<tip-seed>` | **3/3 PASS** | 0 |
| `test/01_unit/compiler/hir/field_index_erased_receiver_spec.spl` | `--no-db --mode=interpreter`, `SIMPLE_BIN=<tip-seed>` | 0/1 FAIL | 1 |

Honest note on `field_index_erased_receiver_spec.spl`: without `SIMPLE_BIN` it fails `absolute runtime/workspace required`; with `SIMPLE_BIN=<tip-seed>` it shells out to `native-build --threads 1`, which the seed worker-pool guard refuses (`error: per-file worker pool refused (hir_workers=0 mir_workers=0, need >= 2): only 1 worker was requested`). This harness refusal is unrelated to `BUG-ERASED-RECEIVER-COLLECTION-METHOD-GAPS-20261209`.

### CU-015 Close Evidence

- `reproducer=test/01_unit/compiler/mir/text_method_erased_receiver_parity_spec.spl` (27/27 PASS)
- `prevention=test/01_unit/compiler/codegen/erased_receiver_index_of_bind_spec.spl` (3/3 PASS)

Note: the 4 documented collection/trait/erased-receiver cases are directly exercised by the 3 live strict-JIT probes above and the Phase 0 Rust Cargo tests (`erased_receiver_owner_dispatch` 10/10 PASS), alongside these two passing SSpec files.

## 2. `BUG-CRANELIFT-F32-ENUM-PAYLOAD-ZERO-20261210` (`verification_pending`)

### Live Strict Cranelift JIT vs Interpreter Probe (`<scratch>/e1/`)

- `<scratch>/e1/bug2_f32_enum_payload.spl` (`pay(Payload.A(1.25))`, `pay(Payload.B)`):
  - Interpreter (`SIMPLE_EXECUTION_MODE=interpreter --mode=interpreter`): `jit=false out=1.25 0.5` (RC=0)
  - Strict Cranelift JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_THRESHOLD=0 SIMPLE_JIT_STRICT=1`): `jit=true out=1.25 0.5` (RC=0)

### SSpec Results on Tip Seed (`SIMPLE_LIB=src`)

| Spec | Mode / Env | Result | RC |
|---|---|---|---|
| `test/01_unit/compiler/95.interp/interpreter/f32_enum_payload_tail_match_jit_spec.spl` | `--no-db`, `SIMPLE_JIT_THRESHOLD=0 SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1` | **4/4 PASS** | 0 |
| `test/01_unit/compiler/95.interp/interpreter/f32_enum_payload_tail_match_jit_spec.spl` | `--no-db --mode=interpreter` (runner executed `@jit_spec_entry` as JIT) | **4/4 PASS** | 0 |
| `test/01_unit/compiler/95.interp/interpreter/f32_payload_merge_shapes_jit_spec.spl` | `--no-db`, `SIMPLE_JIT_THRESHOLD=0 SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1` | **6/6 PASS** | 0 |
| `test/01_unit/compiler/95.interp/interpreter/float_backend_parity_spec.spl` | `--no-db --mode=interpreter`, `SIMPLE_BINARY=<tip-seed>` | **6/6 PASS** | 0 |

### Why Kept `verification_pending` (Honest Exit Check)

All Cranelift JIT verification passes on the tip-rebuilt seed (live strict JIT `1.25 0.5`, `f32_enum_payload_tail_match_jit_spec.spl` 4/4, `f32_payload_merge_shapes_jit_spec.spl` 6/6, `float_backend_parity_spec.spl` 6/6). However, the bug title and db log 2 explicitly hold closure for the **Cranelift native** lane, which was not verified in this JIT wave. It therefore remains honestly at `verification_pending` with refreshed JIT + interpreter receipts and no `close_evidence` row until Cranelift native is verified.

## 3. `seed_jit_erased_float_arg_heap_box_per_call_never_released_2026-11-27` (`verification_pending`)

### Live Strict Cranelift JIT RSS Scaling Probes (`<scratch>/e1/`)

- `<scratch>/e1/bug3_erased_float_200k.spl` (`200,000` iters, `400,000` calls to `g(a) + g(b)` with `val a: f64 = 1.5`, `val b: f64 = 2.5`):
  - `jit=true total=400000`
  - Elapsed: `0:00.11`
  - Max RSS: **`23,736 KiB`**
  - RC=0
- `<scratch>/e1/bug3_erased_float_2m.spl` (`2,000,000` iters, `4,000,000` calls — 10× more calls):
  - `jit=true total=4000000`
  - Elapsed: `0:00.66`
  - Max RSS: **`23,672 KiB`**
  - RC=0
- Scaling delta across 10× calls (`3.6M` extra calls): **`-64 KiB` (flat O(1) RSS)**, confirming `rt_float_release_fresh` reclaims transient boxed float args in the loop.

### SSpec Results on Tip Seed (`SIMPLE_LIB=src`)

| Spec | Mode / Env | Result | RC |
|---|---|---|---|
| `test/01_unit/compiler/erased_float_arg_release_repro_spec.spl` | `--no-db --mode=interpreter` | **1/1 PASS** | 0 |
| `test/01_unit/compiler/erased_float_arg_release_repro_spec.spl` | `--no-db`, `SIMPLE_JIT_THRESHOLD=0 SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1` | **1/1 PASS** | 0 |
| `test/01_unit/compiler/erased_float_arg_release_prevention_spec.spl` | `--no-db --mode=interpreter` | **1/2 FAIL** | 1 |

### Why Kept `verification_pending` (Honest Exit Check)

The runtime fix itself is fully verified on the tip seed (Phase 0 Cargo 1/1 + 5/5 PASS, flat O(1) RSS at 2M iters, repro spec 1/1 PASS in both interpreter and strict JIT). However, `test/01_unit/compiler/erased_float_arg_release_prevention_spec.spl` fails example 2 (`tracks non-escaping untyped parameters and releases fresh BoxFloat args after call`) because it checks for the old helper name `box_args_for_any_params_tracking_floats` in `src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs`.

Current source inspection confirms:
- `src/compiler_rust/compiler/src/mir/lower/array_move.rs`: `fn any_param_non_escaping` (line 845) and `fn compute_non_escaping_any_params` (line 1513) present.
- `src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs`: `box_args_for_any_params_with_options` (lines 354, 357, 1610) and `rt_float_release_fresh` (line 1671) present; `box_args_for_any_params_tracking_floats` was renamed away.

Because Wave E1 does not own `test/`, this prevention spec was not modified here and the bug remains honestly at `verification_pending`. Prior open items recorded in the bug db also remain to be checked before full closure:
- **Stale prevention spec assertion:** update `erased_float_arg_release_prevention_spec.spl` to match `box_args_for_any_params_with_options`.
- **Stage-2/3 native verification:** still open (noted in 2026-12-08 and 2026-12-13 db logs).
- **2026-12-13 Windows `f64?` conditional Enum allocation growth:** 80k strict-JIT `f64?` match loop previously grew 7,160 KiB (`26516 -> 33676 KiB`) due to conditional Enum allocation (db log 3); not re-measured on Linux here (this wave measured the original `g(a) + g(b)` `f64` workload).
