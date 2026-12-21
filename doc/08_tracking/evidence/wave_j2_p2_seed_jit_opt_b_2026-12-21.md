# Wave J2 Verification Evidence — Seed JIT P2 VP Bugs (`f64?` readers / tuple len / hoisted loop / bound proof) (2026-12-21)

- **Lane:** Wave J2 (`work/rel100-carbon-wave-j2-p2-seed-jit-opt-b-20261221`)
- **Base commit (`J_BASE`):** `f1b0aa8e16fa23995841a4e31bf532fc81039c9a`
- **Host / environment:** `linux_aarch64` (NVIDIA GB10)
- **Tip Rust seed binary:** `<tip-seed>` (SHA-256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`)
- **Session ID:** `wave-j2-p2-seed-jit-opt-b`
- **Cargo runs:** None (zero `cargo` runs; zero Rust source edits; live verification ran `<tip-seed>` directly with `SIMPLE_LIB=<worktree>/src`).

## Summary

| Bug ID | Priority | Scope | Disposition | Live Evidence Summary |
|---|---|---|---|---|
| `seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27` | P2 | `configuration_specific/reviewed`, `compiler.mir`, `toolchain=rust_seed`, `execution=jit` | **HELD (`verification_pending`)** | Local `c.unwrap_or(9.0)`, `c.expect("m")`, `h.a.expect("m")`, `mk(0.1).expect("m")`, `tryq(c)`, `tryl(0.1)`, and nil-word `3` are exact (`4591870180066957722`/`3`); `f64_option_inline_layout_spec.spl` 7/7 PASS (`@tag:in-development`); `f64_option_some_print_sink_spec.spl` 3/3 PASS. **However, all 3 non-local `unwrap_or` residual paths still FAIL live on strict JIT**, dropping the low 3 mantissa bits (`4591870180066957722 -> 4591870180066957720`, printing `0.09999999999999998` vs interpreter `0.1`): `mk(0.1).unwrap_or(9.0)`, `h.a.unwrap_or(9.0)`, and `c.unwrap_or(def_fn())`. |
| `seed_jit_any_typed_tuple_len_returns_minus_one_2026-11-27` | P2 | `configuration_specific/reviewed`, `jit.cranelift`, `execution=jit`, `backend=cranelift` | **CLOSED (P2)** | `inline_runtime_len_value` + `rt_tuple_len` present in `src/compiler_rust/compiler/src/codegen/instr/helpers.rs:54-231`. Live strict JIT matches interpreter (`any_tuple=3`, `untyped_tuple=3`, `untyped_array=3`, `untyped_text=2`, `untyped_dict=2`, `combo=332`, `t2=2 t4=4`, `RC=0`); tag-4 enums return `-1`. New `seed_jit_any_typed_tuple_len_spec.spl` 2/2 PASS; `rt_tuple_len_env_vars_spec.spl` 2/2 PASS; `rt_tuple_len_env_vars_prevention_spec.spl` 6/6 PASS; `jit_cross_module_tuple_field_read_spec.spl` 8/8 PASS. |
| `seed_jit_hoisted_loop_data_ptr_reaches_generic_array_get_2026-11-27` | P2 | `configuration_specific/reviewed`, `toolchain.bootstrap_seed`, `stage=seed`, `execution=jit`, `backend=cranelift` | **CLOSED (P2)** | `array_handle_for_generic_get` present in `src/compiler_rust/compiler/src/mir/lower/lowering_expr_struct.rs:415`. Live strict JIT matches interpreter for both parameter and local `u64`-indexed bound loops (`f64=975`, `i32=47`, `i16=47`, `text=abcd`, `pairs=46`, `u64=60`, `u32=18`, `RC=0`). New `seed_jit_hoisted_loop_generic_elements_spec.spl` 2/2 PASS; `array_get_unsigned_index_prevention_spec.spl` 2/2 PASS; `array_get_u8_index_spec.spl` 1/1 PASS. |
| `seed_jit_len_bound_proof_accepts_non_array_receiver_2026-11-27` | P2 | `configuration_specific/reviewed`, `toolchain.bootstrap_seed`, `stage=seed`, `execution=jit` | **CLOSED (P2)** | `array_local_for_len_expr` (`lowering_core.rs:1095`) and `rt_tuple_len` (`lowering_expr_method.rs:2629`) present. Live strict JIT matches interpreter (`tlen=3 u64_s=74003 i64_c=50 text_ts=13`, `len2=2 sum4=10 arr_sum=60`, `RC=0`). CLI `--emit-mir` confirms tuple/text loops emit NO `rt_array_data_ptr`/`rt_array_is_byte_packed` while control `[u64]` array loop hoists both. New `seed_jit_len_bound_proof_non_array_spec.spl` 2/2 PASS; `for_in_runtime_tuple_decode_spec.spl` 17/17 PASS; `tuple_array_local_text_provenance_spec.spl` 6/6 PASS. |

---

## 1. `seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27` — HELD (`verification_pending`)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/mir/float_option_inline.rs` (56,627 bytes) is present for typed local `f64?` inline `(tag, bits)` representation.
  - `src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs:366-496` handles `rt_unwrap_or_self` / `rt_unwrap_or_trap`; non-local `unwrap_or` receivers and non-literal/non-local defaults still route through the lossy dynamic `rt_unwrap_or_value`.
- **Direct live probe (`SIMPLE_RUST_SEED_WARNING=0 SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1` vs `interpreter`):**
  - Passing paths on strict JIT (`RC=0`):
    - `local_unwrap_or_ok=true` (`c_local_b=4591870180066957722`)
    - `local_expect_ok=true`
    - `field_expect_ok=true` (`ha_exp_b=4591870180066957722`)
    - `mk_exp_b=4591870180066957722`
    - `tryq_ok=true`, `tryl_ok=true`
    - `nilword_unwrap_or_ok=true`, `nilword_expect_ok=true`, `nilword_try_ok=true`, `nilword_field_unwrap_or_ok=true`
  - **Failing paths on strict JIT (`RC=0`, exact `0.1` bits are `4591870180066957722`):**
    - `call_unwrap_or_ok=false val=0.09999999999999998` (`mk_b=4591870180066957720`, interpreter `0.1`)
    - `field_unwrap_or_ok=false val=0.09999999999999998` (`ha_b=4591870180066957720`, interpreter `0.1`)
    - `nonlocal_def_unwrap_or_ok=false val=0.09999999999999998` (`df_b=4591870180066957720`, interpreter `0.1`)
- **Existing specs run (`--mode=interpreter`):**
  - `test/01_unit/language/f64_option_inline_layout_spec.spl`: `7 total, 7 passed, 0 failed` (`RC=0`; carries `@tag:in-development`).
  - `test/01_unit/language/f64_option_some_print_sink_spec.spl`: `3 total, 3 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/mir/jit_f64_option_equality_prevention_spec.spl`: `2 total, 2 passed, 0 failed` with `SIMPLE_RUST_SEED_WARNING=0` (`1/2` under default seed warning stderr banner).
  - `test/01_unit/language/f64_option_some_exact_payload_spec.spl`: `3 total, 2 passed, 1 failed` (`RC=1`; JIT example passed, interpreter failed `expected mismatch 0 f32 0, got mismatch 0 f32 2`, separate `f32` interpreter scope).
- **Why HELD:**
  - All 3 non-local `unwrap_or` residual cases (`mk(0.1).unwrap_or(9.0)`, `h.a.unwrap_or(9.0)`, `c.unwrap_or(def_fn())`) still lose the low 3 mantissa bits (`7722 -> 7720`) live on `<tip-seed>`.
  - Recorded `fail` receipt `rcpt_j2_f64_opt_nonlocal_unwrap_or_20261221` on `crit_f64_opt_nonlocal_unwrap_or` and blocker `blk_j2_f64_opt_nonlocal_unwrap_or` so `tracking_policy_evaluate_acceptance` refuses closure (`refused_contradictory_failure`).

## 2. `seed_jit_any_typed_tuple_len_returns_minus_one_2026-11-27` — CLOSED (P2)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/codegen/instr/helpers.rs:54-231`: `inline_runtime_len_value` dispatches heap tag 4 through declared `rt_tuple_len` func ref (hosted targets only).
- **Direct live probe (`SIMPLE_RUST_SEED_WARNING=0 SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1` vs `interpreter`):**
  - Both engines (`RC=0`): `any_tuple=3`, `untyped_tuple=3`, `untyped_array=3`, `untyped_text=2`, `untyped_dict=2`, `combo=332`.
  - Mixed/varied tuples (`RC=0`): `t2=2 t4=4` on both engines.
  - Non-tuple tag-4 enums under strict JIT (`RC=0`): `enum_red=-1 enum_blue=-1`. (Interpreter rejects `enum.len()` semantically with `method len not found on type enum`.)
- **Specs run:**
  - New `test/01_unit/compiler/jit/seed_jit_any_typed_tuple_len_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`, `std.spec.engine_probe.run_under_engine`).
  - Existing `test/01_unit/lib/sffi/rt_tuple_len_env_vars_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
  - Existing `test/01_unit/lib/sffi/rt_tuple_len_env_vars_prevention_spec.spl`: `6 total, 6 passed, 0 failed` (`RC=0`).
  - Existing `test/01_unit/bugs/jit_cross_module_tuple_field_read_spec.spl`: `8 total, 8 passed, 0 failed` (`RC=0`).
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/jit/seed_jit_any_typed_tuple_len_spec.spl`
  - `prevention=test/01_unit/lib/sffi/rt_tuple_len_env_vars_spec.spl`

## 3. `seed_jit_hoisted_loop_data_ptr_reaches_generic_array_get_2026-11-27` — CLOSED (P2)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/mir/lower/lowering_expr_struct.rs:415,750,811`: `array_handle_for_generic_get` re-lowers the array handle for generic `rt_array_get` / `rt_array_get_text` / `rt_index_get` when a hoisted data pointer is active.
- **Direct live probe (`SIMPLE_RUST_SEED_WARNING=0 SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1` vs `interpreter`):**
  - Parameter arrays (`RC=0`, both engines): `param f64=975 i32=47 i16=47 text=abcd` and `pairs=46`.
  - Local arrays + typed controls (`RC=0`, both engines): `local f64=975 i32=47 i16=47 text=abcd` and `u64=60 u32=18`.
- **Specs run:**
  - New `test/01_unit/compiler/jit/seed_jit_hoisted_loop_generic_elements_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`, `std.spec.engine_probe.run_under_engine`).
  - Existing `test/01_unit/compiler/95.interp/array_get_unsigned_index_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
  - Existing `test/01_unit/compiler/95.interp/array_get_u8_index_spec.spl`: `1 total, 1 passed, 0 failed` (`RC=0`).
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/jit/seed_jit_hoisted_loop_generic_elements_spec.spl`
  - `prevention=test/01_unit/compiler/95.interp/array_get_unsigned_index_prevention_spec.spl`

## 4. `seed_jit_len_bound_proof_accepts_non_array_receiver_2026-11-27` — CLOSED (P2)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs:1095`: `array_local_for_len_expr` restricts loop bound proof to `HirType::Array`.
  - `src/compiler_rust/compiler/src/mir/lower/lowering_expr_method.rs:2629`: typed tuple `.len()` lowers to `rt_tuple_len`.
- **Direct live probe (`SIMPLE_RUST_SEED_WARNING=0 SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1` vs `interpreter`):**
  - Both engines (`RC=0`): `tlen=3 u64_s=74003 i64_c=50 text_ts=13`.
- **MIR inspection (`<tip-seed> compile --emit-mir`):**
  - Tuple loop: emits `Pure("rt_tuple_len")`; NO `rt_array_data_ptr`, NO `rt_array_is_byte_packed`.
  - Text loop: NO `rt_array_data_ptr`, NO `rt_array_is_byte_packed`.
  - Control `[u64]` array loop: emits both `Pure("rt_array_data_ptr")` and `Pure("rt_array_is_byte_packed")`.
- **Specs run:**
  - New `test/01_unit/compiler/jit/seed_jit_len_bound_proof_non_array_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`, `std.spec.engine_probe.run_under_engine`).
  - Existing `test/01_unit/compiler/50.mir/for_in_runtime_tuple_decode_spec.spl`: `17 total, 17 passed, 0 failed` (`RC=0`).
  - Existing `test/01_unit/compiler/50.mir/tuple_array_local_text_provenance_spec.spl`: `6 total, 6 passed, 0 failed` (`RC=0`).
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/jit/seed_jit_len_bound_proof_non_array_spec.spl`
  - `prevention=test/01_unit/compiler/50.mir/for_in_runtime_tuple_decode_spec.spl`
