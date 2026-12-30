# Lane W3-OPT-PAT-PRIM-TRAIT-P1 Evidence (`release/1.0.0`)

- **Date:** 2026-12-27
- **Lane:** `W3-OPT-PAT-PRIM-TRAIT-P1` (`work/rel100-w3-optpat-primtrait-p1-20261227`)
- **Host:** `linux_x86_64`
- **Base Commit:** `d4982aa01d8127fa309fe29600fc3e1ee5a6329c` (`origin/release/1.0.0`)
- **Stage 4a Pure-Simple Binary (read-only):** `/home/yoon/dev/wt-rel100-bootstrap/build/p4a-seed-eecfd67a/simple-debug`
  - **SHA-256:** `eecfd67abd6eed2d8c06c9582a2d149bfd12c73c175e27655588cfc2473124b9` (invoked with `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0`)
- **Rust Seed Binary (read-only):** `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple`
  - **SHA-256:** `448cdc015a510559143c5cf2b158169f9565f58f58348996dc62a5721fe2f4e4`

---

## Summary & Single-Writer Recommendations

| # | Bug ID | `bug_db.sdn` Status | Per-Bug Shard Status | Action / Fix | Recommended Status |
|---|---|---|---|---|---|
| 1 | `option_pattern_accepted_on_non_option_scrutinee_2026-07-27` | `open` | `verification_pending` | Fixed 2 remaining pure-Simple gaps: (a) escalated `Option method '`, `Option pattern '`, and `Result method 'unwrap_or' default argument type mismatch` in default Advisory `collect_module_fn_value_receipt_v1`; (b) replaced raw `{recv_resolved.kind}` formatting in `inference_expr_calls.spl:500` with `self.nil_compare_type_name(recv_resolved)` + `Function` arm. | **`MOVE TO VP`** (`bug_db.sdn`: `open` -> `verification_pending`, matching shard; needs next Stage 3/4 rebuild to verify live native Phase 3 rejection of `Option method '` / dead-branch `unwrap_or` and zero bootstrap census hits) |
| 2 | `primitive_receiver_trait_impl_dispatch_2026-08-07` | `open` | `closed` (2026-12-19, `p1vp-V1`) | Already fixed across pure-Simple HIR/semantics/MIR + Rust seed interpreter/JIT; independently re-verified end-to-end on `linux_x86_64` across Stage 4a LLVM native builds + Rust seed specs (10 distinct passing `_spec.spl` files, 5/5 native fixtures passing). | **`CLOSE`** (`bug_db.sdn`: `open` -> `closed`, syncing stale `bug_db.sdn` row with already-closed per-bug shard) |

---

## 1. Bug 1: `option_pattern_accepted_on_non_option_scrutinee_2026-07-27`

- **Title:** `Some(_) patterns and .unwrap_or are silently accepted on non-Option values`
- **Recommended Status:** **`MOVE TO VP`** (`open` -> `verification_pending` in `doc/08_tracking/bug/bug_db.sdn`, matching `doc/08_tracking/bug/db/option_pattern_accepted_on_non_option_scrutinee_2026-07-27.sdn`)

### 1.1 Audit & Root Cause

Live probes on Stage 4a `simple-debug` (`eecfd67abd6e`) and the Rust seed (`448cdc015a51`) confirmed what was already fixed vs. what remained broken in pure-Simple:

- **Already working on Stage 4a (`eecfd67abd6e`) & Rust seed (`448cdc015a51`):**
  - `match_some_on_i64.spl` (`match 6: case Some(i)`): rejected at Phase 3 with `error[SPL-PAT-001]: pattern Some(_) expects Option<T>, found 'i64'` on Stage 4a `run` (`RC=1`), Stage 4a `native-build --backend llvm` (`BUILD_RC=1`), Rust seed interpreter (`RC=1`), and Rust seed JIT (`RC=1`).
  - `if_val_some_on_i64.spl` (`if val Some(k) = 6`): rejected at Phase 3 with `error[SPL-PAT-001]` on Stage 4a `run` (`RC=1`), Stage 4a `native-build --backend llvm` (`BUILD_RC=1`), Rust seed interpreter (`RC=1`), and Rust seed JIT (`RC=1`).
  - `control_real_option.spl` (`val o: i64? = 42; o.unwrap_or(7)`): compiles and prints `ok=42` (`RC=0`) on Stage 4a `run`, Stage 4a `native-build --backend llvm`, Rust seed interpreter, and Rust seed JIT.
- **Still broken in pure-Simple (reproduced live on Stage 4a `simple-debug`):**
  1. **Default Advisory gate omitted Option/Result method diagnostics (`src/compiler/80.driver/hir_typecheck_consumer_v1.spl`):**
     `option_shape_severity_verdict_v1` classified `Option method '`, `Option pattern '`, and `Result method 'unwrap_or' default argument type mismatch` as `MandatoryError` for `collect_module_typecheck_receipt_v1`, but the default Advisory gate `collect_module_fn_value_receipt_v1` (used by default `run` / `compile` / `native-build`) escalated only `[SPL-PAT-001]` and silently dropped those three diagnostic classes.
     - Live reproduction on Stage 4a `simple-debug`:
       - `unwrap_or_on_i64.spl` passed Phase 3 typecheck with zero errors and only failed later at runtime (`Interpret error: unresolved method call: unwrap_or`) or MIR lowering (`MIR lowering error: unresolved method call: unwrap_or`).
       - `dead_unwrap_or.spl` (`if false: val uo = n.unwrap_or(-99)` plus `val o: i64? = 42; val bad = o.unwrap_or("bad"); print("SURVIVED")`) passed Phase 3 AND executed to completion printing `SURVIVED` (`RC=0`)!
  2. **Raw enum formatting in `Option method '...'` diagnostic (`src/compiler/30.types/type_infer/inference_expr_calls.spl:500`):**
     Line 500 interpolated `{recv_resolved.kind}` directly (printing `found 'HirTypeKind::Int(64, true)'` / `<enum@0x...>` in native builds) instead of `self.nil_compare_type_name(recv_resolved)` (which prints `'i64'`, `'text'`, etc., matching `SPL-PAT-001` in `inference_control.spl`). Also added the missing `case Function(_, _, _): "fn"` arm in `nil_compare_type_name` (`src/compiler/30.types/type_infer/inference_expr.spl`).

### 1.2 Fixes Applied

- `src/compiler/80.driver/hir_typecheck_consumer_v1.spl`: Escalated `Option method '`, `Option pattern '`, and `Result method 'unwrap_or' default argument type mismatch` in `collect_module_fn_value_receipt_v1` to `errors` in default builds (with the same `(env_get("SIMPLE_BOOTSTRAP") ?? "") != "1"` counted-warning guard as `SPL-PAT-001`).
- `src/compiler/30.types/type_infer/inference_expr_calls.spl`: Replaced `{recv_resolved.kind}` with `{self.nil_compare_type_name(recv_resolved)}` in the `Option method '{method_name}' requires an optional receiver` diagnostic.
- `src/compiler/30.types/type_infer/inference_expr.spl`: Added `case Function(_, _, _): "fn"` to `nil_compare_type_name`.
- `test/01_unit/compiler/type_infer/option_method_receiver_spec.spl`: Asserted clean `found 'i64'` type rendering.
- `test/01_unit/compiler/driver/option_shape_advisory_escalation_spec.spl`: Added `collect_module_fn_value_receipt_v1` regression coverage for `6.unwrap_or(9)` (`found 'i64'`), `Option<i64>.unwrap_or("bad")`, `Result<i64, text>.unwrap_or("bad")`, and valid `Option<i64>.unwrap_or(9)`.

### 1.3 Passing `_spec.spl` Evidence (12 Distinct Existing Spec Files)

| Spec Path | Runtime | Result | Counts |
|---|---|---|---|
| `test/01_unit/compiler/driver/option_shape_advisory_escalation_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | `5/5` |
| `test/01_unit/compiler/type_infer/option_method_receiver_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | `2/2` |
| `test/01_unit/compiler/type_infer/option_non_option_scrutinee_unwrap_or_repro_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | `3/3` |
| `test/01_unit/compiler/type_infer/option_pattern_scrutinee_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | `6/6` |
| `test/01_unit/compiler/type_infer/option_while_val_and_receiver_regression_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | `6/6` |
| `test/01_unit/compiler/type_infer/option_pattern_after_nil_guard_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |
| `test/01_unit/compiler/type_infer/option_pattern_migrated_sites_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |
| `test/01_unit/compiler/type_infer/if_val_plain_value_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |
| `test/01_unit/compiler/type_infer/if_val_plain_value_prevention_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |
| `test/01_unit/compiler/lint/frontend_diag/option_pattern_non_option_scrutinee_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |
| `test/01_unit/compiler/hir/match_some_on_plain_i64_is_compile_error_spec.spl` | Rust seed (`SIMPLE_BINARY=$SEED`) | PASS | `5/5` |
| `test/01_unit/compiler/interpreter/option_on_non_option_scrutinee_class_spec.spl` | Rust seed (`--run-all`, interp + JIT) | PASS | `4/4` |

`close_evidence reproducer=test/01_unit/compiler/type_infer/option_non_option_scrutinee_unwrap_or_repro_spec.spl prevention=test/01_unit/compiler/driver/option_shape_advisory_escalation_spec.spl`

### 1.4 Why `MOVE TO VP` (Not `CLOSE` Yet)

- The new `collect_module_fn_value_receipt_v1` escalation for `Option method '` / `Option pattern '` / `Result.unwrap_or` default mismatches is verified in unit/driver specs on the interpreter, while the prebuilt Stage 4a binary (`eecfd67abd6e`) predates this commit.
- Final closure awaits the next Stage 3/4 rebuild confirming live Phase 3 rejection of `unwrap_or_on_i64.spl` and `dead_unwrap_or.spl`, zero `SIMPLE_BOOTSTRAP=1` closure hits, and removal of `@tag:in-development` on `option_on_non_option_scrutinee_class_spec.spl`.

---

## 2. Bug 2: `primitive_receiver_trait_impl_dispatch_2026-08-07`

- **Title:** `Trait impl on primitive Self honoured only by interpreter; JIT fails open, native SIGSEGVs`
- **Per-Bug Shard Status:** Already `closed` (`2026-12-19`, `p1vp-V1`) in `doc/08_tracking/bug/db/primitive_receiver_trait_impl_dispatch_2026-08-07.sdn`
- **Recommended Status:** **`CLOSE`** (sync stale `open` row in `doc/08_tracking/bug/bug_db.sdn` -> `closed`)

### 2.1 Audit & Re-Verification on `linux_x86_64`

All previously landed fixes across pure-Simple (`20.hir` primitive method identity, `35.semantics` `primitive_type_key` registration & solver fallback, `50.mir` scalar trait dispatch, RTI full method keys, and `trait_receiver_identity` / `enum_match_expr_type` default-method `self` dispatch) and the Rust seed (interpreter declared-width side table + `Value::UInt`, JIT `text`/`numeric` `.hash` and `str.<m>` -> `text.<m>` resolution) are present on `release/1.0.0`. No remaining defect was found.

### 2.2 Passing `_spec.spl` Evidence (10 Distinct Existing Spec Files)

| Spec Path | Runtime | Result | Counts |
|---|---|---|---|
| `test/01_unit/language/primitive_receiver_trait_impl_dispatch_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS (`15/15`) |
| `test/01_unit/language/primitive_receiver_trait_impl_dispatch_class_spec.spl` | Rust seed (interp + Cranelift JIT) | PASS | PASS (`3/3`) |
| `test/03_system/compiler/primitive_trait_identity_native_spec.spl` | Stage 4a `simple-debug` LLVM (`SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_NO_BOOTSTRAP_DELEGATE=1`) | PASS | `2/2` |
| `test/01_unit/compiler/hir/primitive_method_identity_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |
| `test/01_unit/compiler/mir/primitive_trait_identity_mir_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |
| `test/01_unit/compiler/mir/primitive_trait_default_self_mir_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |
| `test/02_integration/compiler/primitive_trait_identity_hir_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |
| `test/01_unit/compiler/mir/scalar_trait_visibility_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |
| `test/01_unit/compiler/hir/rti_primitive_trait_method_rows_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |
| `test/01_unit/lib/wa_src_lane7_hash_workaround_spec.spl` | Rust seed `--mode=interpreter --no-db` | PASS | PASS |

`close_evidence reproducer=test/01_unit/language/primitive_receiver_trait_impl_dispatch_spec.spl prevention=test/03_system/compiler/primitive_trait_identity_native_spec.spl`

### 2.3 Stage 4a Direct LLVM Native Build & Execution Matrix (`eecfd67abd6e`, `linux_x86_64`)

| Fixture | Build (`native-build --backend llvm`) | Run | Output |
|---|---|---|---|
| `test/fixtures/compiler/primitive_trait_identity/main.spl` | `BUILD_RC=0` | `RUN_RC=0` | `PRIMITIVE_TRAIT_IDENTITY_OK` |
| `test/fixtures/compiler/primitive_trait_identity/generic_rejected.spl` | `BUILD_RC=1` (expected reject) | N/A | `MIR lowering error: ambiguous scalar trait method: mark` |
| `test/fixtures/repro/compiler/primitive_trait_impl_dispatch_native_min.spl` | `BUILD_RC=0` | `RUN_RC=0` | `f32 = 1006`, `text = 1001` |
| `test/fixtures/repro/compiler/primitive_trait_impl_dispatch_repro.spl` | `BUILD_RC=0` | `RUN_RC=0` | `PASS struct(control)=5001, text=1001, i64=1002, i32=1003, bool=1004, f32=1006, f64=1007, ALL PASS` |
| `test/01_unit/language/probe_primitive_receiver_trait_impl_dispatch.spl` | `BUILD_RC=0` | `RUN_RC=0` | `PASS text/i64/bool/f64/i32/f32/u64/struct_control, ALL PASS` |
