# Wave J1 Verification Evidence — Seed JIT Option / `f64?` & Untyped Enum Match P2 VP Bugs (2026-12-21)

- **Lane:** Wave J1 (`work/rel100-carbon-wave-j1-p2-seed-jit-opt-a-20261221`)
- **Base commit (`J_BASE`):** `f1b0aa8e16fa23995841a4e31bf532fc81039c9a`
- **Host / environment:** `linux_aarch64` (NVIDIA GB10)
- **Tip Rust seed binary:** `<tip-seed>` (SHA-256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`)
- **Cargo runs:** None (per Wave J rule; live verification ran `<tip-seed>` directly with `SIMPLE_LIB=<worktree>/src` and `SIMPLE_RUST_SEED_WARNING=0` where noted).
- **Not run in this lane:** `cargo` Rust tests, Stage-2/3 native compilation, LLVM native backend, C runtime twin.

## Summary

| Bug ID | Priority | Scope | Disposition | Live Evidence Summary |
|---|---|---|---|---|
| `seed_jit_any_match_bare_none_arm_misses_user_enum_none_2026-11-27` | P2 | `configuration_specific/reviewed`, `toolchain.bootstrap_seed`, `stage=seed`, `execution=jit`, `backend=cranelift` | **CLOSED (P2)** | `erased_none_arm_condition` / `rt_is_none_variant` present in tip source. New `seed_jit_any_match_bare_none_arm_spec.spl` 2/2 PASS (`RC=0`, strict JIT == interpret); `enum_payload_inline_none_contexts_spec.spl` 5/5 PASS (`RC=0`). Covers `Opt.None`, `Opt.Some(4)`, expr match, `Q.None`/`Q.Here(7)`, `nil:` arm on `Q.None`/`Col.Red`/`nil`, builtin `None`, 3 `None`-declaring enums with mixed variant order, and `Result` `Ok`/`Err` non-match. |
| `seed_jit_any_match_bare_some_arm_takes_user_enum_unit_variant_2026-11-27` | P2 | `configuration_specific/reviewed`, `toolchain.bootstrap_seed`, `stage=seed`, `execution=jit`, `backend=cranelift` | **CLOSED (P2)** | `user_option_shaped_enums` present in tip source. New `seed_jit_any_match_bare_some_arm_spec.spl` 2/2 PASS (`RC=0`, strict JIT == interpret); `generic_enum_construct_spec.spl` 10/10 PASS (`RC=0`). Covers `Opt.Some(4)`, `Opt.Nope`, `if val Some(v)`, expr match `=>`, raw `parse_int()`, `Col.Red`, and generic `Bi<i64>.Some(7)`/`Bi<i64>.None`. |
| `seed_jit_erased_f64_option_some_binds_raw_bits_2026-11-27` | P2 | `configuration_specific/reviewed`, `toolchain.bootstrap_seed`, `stage=seed`, `execution=jit` | **CLOSED (P2)** | `coerce_args_for_param_slots` calls `rt_option_float_bits` in tip source. New `seed_jit_erased_f64_option_some_spec.spl` 2/2 PASS (`RC=0`, strict JIT == interpret); `f64_option_inline_layout_spec.spl` 7/7 PASS (`RC=0`, 6 strict-JIT + 1 interpreter). Covers `f64? = Some(1.5)`, `Some(0.1)`, `relay`, `mk`, raw `f64? = 0.1`, `None`, generic `id<T>`, direct `Some(2.5)`, `Option<f64> = Some(1.75)`, and untyped struct method parameter. |
| `seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27` | P2 | `configuration_specific/reviewed`, `jit.cranelift`, `execution=jit`, `backend=cranelift` | **CLOSED (P2)** | `read_present_float_option_payload` / `rt_option_float_bits` present in tip source. New `seed_jit_explicit_f64_option_some_readers_spec.spl` 2/2 PASS (`RC=0`, strict JIT == interpret for `f64?`, strict JIT for `f32?`); `f64_option_inline_layout_spec.spl` 7/7 PASS (`RC=0`, 6 strict-JIT + 1 interpreter). Covers `??`, `if val`, `.unwrap()`, `match`, `mk()`, `mko()`, `[f64?]`, `Holder.a`, `[f64].at(0)`, `pick<T>`, `0.1`, denormals (1/2/9), `1e-300`, `-0.0`, `inf`, NaN payload bits, and JIT `f32?`. |

---

## 1. `seed_jit_any_match_bare_none_arm_misses_user_enum_none_2026-11-27` — CLOSED (P2)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/hir/lower/expr/control.rs:2166,2358,2892`: `erased_none_arm_condition` emits `rt_is_none_variant` when user `None`-declaring enums are present (`stmt_lowering.rs:5704,5924` also use it).
- **Direct probes (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1` and `SIMPLE_EXECUTION_MODE=interpreter` on `<tip-seed>`):**
  - Single-enum & `nil:` probe (`RC=0` on both): `opt_none=-5`, `opt_some=4`, `opt_expr_none=-5`, `q_none=-5`, `q_here=1`, `q_nil=-5`, `col_red_nil=1`, `nil_nil=-5`, `res_ok_none=1`, `res_err_none=1`, `builtin_none=-5`.
  - Multi-enum (`N1`/`N2`/`N3` with differing variant orders) & `Result` probe (`RC=0` on both): `n1=1 a=0 n2=1 b=0 n3=1 c=0 r=0 re=0 nil_n2=1 nil_c=0`.
- **New CU-015 spec:** `test/01_unit/compiler/jit/seed_jit_any_match_bare_none_arm_spec.spl` (uses `std.spec.engine_probe.run_under_engine`, restores `SIMPLE_JIT_STRICT` via `env_remove_process`, temp files under `get_temp_dir()` cleaned up before every `expect(...)`)
  - Result: `2 total, 2 passed, 0 failed` (`RC=0`).
- **Existing spec:** `test/01_unit/compiler/50.mir/enum_payload_inline_none_contexts_spec.spl` (`--mode=interpreter`)
  - Result: `5 total, 5 passed, 0 failed` (`RC=0`).
- **Scope note:** Stage-2/3 native verification and bytecode VM constructors remain outside this `stage=seed`, `execution=jit`, `backend=cranelift` bug's scope.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/jit/seed_jit_any_match_bare_none_arm_spec.spl`
  - `prevention=test/01_unit/compiler/50.mir/enum_payload_inline_none_contexts_spec.spl`

## 2. `seed_jit_any_match_bare_some_arm_takes_user_enum_unit_variant_2026-11-27` — CLOSED (P2)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/hir/lower/expr/control.rs:2622,2756,2842`: `user_option_shaped_enums` guards bare `Some(v)` arms and binders for user enums declaring `Some`/`None`.
- **Direct probes (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1` and `SIMPLE_EXECUTION_MODE=interpreter` on `<tip-seed>`):**
  - Core probe (`RC=0` on both): `opt_some=4`, `opt_nope=-5`, `if_val_some=4`, `if_val_nope=-5`, `expr_some=4`, `expr_nope=-6`, `raw_some=12`, `raw_none=-5`, `col_red=1`.
  - Generic `Bi<i64>` probe (`RC=0` on both): `bi_some=7 bi_none=-5`.
  - Note: declaring a user `enum Option:` is now rejected up front on strict JIT by the built-in shadowing guard (`SIMPLE_JIT_STRICT: cannot declare enum 'Option': 'Option' is a built-in type name and cannot be shadowed`).
- **New CU-015 spec:** `test/01_unit/compiler/jit/seed_jit_any_match_bare_some_arm_spec.spl` (uses `std.spec.engine_probe.run_under_engine`, restores `SIMPLE_JIT_STRICT` via `env_remove_process`, temp files under `get_temp_dir()` cleaned up before every `expect(...)`)
  - Result: `2 total, 2 passed, 0 failed` (`RC=0`).
- **Existing spec:** `test/01_unit/compiler/95.interp/generic_enum_construct_spec.spl` (`--mode=interpreter`)
  - Result: `10 total, 10 passed, 0 failed` (`RC=0`).
- **Additional verified spec (not cited in closure set):** `test/01_unit/interpreter/optional_unwrap_payload_spec.spl` `11 total, 11 passed, 0 failed` (`RC=0`).
- **Scope note:** Stage-2/3 native verification remains outside this `stage=seed`, `execution=jit`, `backend=cranelift` bug's scope.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/jit/seed_jit_any_match_bare_some_arm_spec.spl`
  - `prevention=test/01_unit/compiler/95.interp/generic_enum_construct_spec.spl`

## 3. `seed_jit_erased_f64_option_some_binds_raw_bits_2026-11-27` — CLOSED (P2)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs:370,408,772`: `coerce_args_for_param_slots` converts `f64?`/`Option<f64>` arguments bound to erased `ANY` params via `rt_option_float_bits`.
- **Direct probes (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1` and `SIMPLE_EXECUTION_MODE=interpreter` on `<tip-seed>`):**
  - Core probe (`RC=0` on both): `S1.5`, `eq01=true`, `relay=0.1`, `mk=true`, `raw01=true`, `N`, `S1.5`, `S2.5`, `S1.75`.
  - Untyped struct method parameter probe (`RC=0` on both): `method_eq=true`.
- **New CU-015 spec:** `test/01_unit/compiler/jit/seed_jit_erased_f64_option_some_spec.spl` (uses `std.spec.engine_probe.run_under_engine`, restores `SIMPLE_JIT_STRICT` via `env_remove_process`, temp files under `get_temp_dir()` cleaned up before every `expect(...)`)
  - Result: `2 total, 2 passed, 0 failed` (`RC=0`).
- **Existing spec:** `test/01_unit/language/f64_option_inline_layout_spec.spl` (`--mode=interpreter`, spawns `strict_backend_mode_probe`)
  - Result: `7 total, 7 passed, 0 failed` (`RC=0`; 6 strict-JIT examples + 1 interpreter example, including `any` and dict round-trips).
- **Honest residual note:** The historical shard documents separate out-of-scope residuals (user enum `Ef.Some(0.1)`, generic `Bi<f64>.Some(0.5)`, erased `f32? Some(0.5)`) and heap-boxing cost (`seed_jit_erased_float_arg_heap_box_per_call_never_released_2026-11-27`).
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/jit/seed_jit_erased_f64_option_some_spec.spl`
  - `prevention=test/01_unit/language/f64_option_inline_layout_spec.spl`

## 4. `seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27` — CLOSED (P2)

- **Source inspection:**
  - `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs:4362,4374`: `read_present_float_option_payload` invokes `rt_option_float_bits`.
- **Direct probes (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1` and `SIMPLE_EXECUTION_MODE=interpreter` on `<tip-seed>`):**
  - Strict JIT (`RC=0`): `coalesce=0.1 eq=true`, `if_val=0.1 eq=true`, `unwrap=0.1 eq=true`, `match=0.1 eq=true`, `mk_eq=true`, `arr_eq=true`, `field_eq=true`, `f32_coalesce_eq=true f32_unwrap_eq=true`, `nan_bits_eq=true`, `denorm2_eq=true`.
  - Interpreter (`RC=0`): all `f64?` checks `true`; `f32_coalesce_eq=false f32_unwrap_eq=false` because the interpreter preserves `f32?` payloads at `f64` precision (`0.1_f64 != 0.1_f32`).
- **Honest note on existing `f64_option_some_exact_payload_spec.spl`:**
  - Result on `<tip-seed>`: `3 total, 2 passed, 1 failed` (`RC=1`). Both JIT examples PASSED (`mismatch 0 f32 0`, `bits mismatch 0`); only the interpreter example failed (`expected mismatch 0 f32 0, got mismatch 0 f32 2`) due to the interpreter `f32?` precision difference above. It is **not** cited as a passing CU-015 spec.
- **New CU-015 spec:** `test/01_unit/compiler/jit/seed_jit_explicit_f64_option_some_readers_spec.spl` (uses `std.spec.engine_probe.run_under_engine`, restores `SIMPLE_JIT_STRICT` via `env_remove_process`, temp files under `get_temp_dir()` cleaned up before every `expect(...)`)
  - Result: `2 total, 2 passed, 0 failed` (`RC=0`; `f64_mismatch=0 bits_mismatch=0` matching interpreter, `f32_coalesce_eq=true f32_unwrap_eq=true` on strict JIT).
- **Existing spec:** `test/01_unit/language/f64_option_inline_layout_spec.spl` (`--mode=interpreter`, spawns `strict_backend_mode_probe`)
  - Result: `7 total, 7 passed, 0 failed` (`RC=0`; 6 strict-JIT examples + 1 interpreter example, including `nilword 0`).
- **Additional verified specs (not cited in closure set):** `f64_option_escaping_lifetime_spec.spl` 3/3 PASS (`RC=0`), `f64_option_some_print_sink_spec.spl` 3/3 PASS (`RC=0`), `jit_option_f32_u64_payload_spec.spl` 5/5 PASS (`RC=0`).
- **Scope note:** Stage-2/3 native and LLVM backend verification remain outside this `execution=jit`, `backend=cranelift` bug's scope.
- **CU-015 close evidence:**
  - `reproducer=test/01_unit/compiler/jit/seed_jit_explicit_f64_option_some_readers_spec.spl`
  - `prevention=test/01_unit/language/f64_option_inline_layout_spec.spl`
