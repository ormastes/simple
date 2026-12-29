# W21-A Evidence: `seed_struct_argument_copied_when_optional_field_read_2026-12-24` (`2026-12-29`)

- Worktree: `/tmp/wt-w21-a`
- Branch: `work/w21a-seed-exists-copy-p1-20261229`
- Base (`source_sha`): `6dd3da32a58298aded8797ed6e8dedfe08d4d3f8` (`origin/release/1.0.0`)
- Environment: `linux_aarch64` (`thor`, 14 CPUs, 122 GiB RAM, 0 B swap)
- Rebuilt LLVM-23 release seed (`/tmp/w21a-seed-target/release/simple`): `sha256=ca64fd123327b53dce014106445b619fee4c005385fdc4ff5558f70a60934dc6`

## Root Cause

HIR's `lower_exists_check` (`src/compiler_rust/compiler/src/hir/lower/expr/control.rs`) lowers `x.?` in value position to:

```rust
LetIn(s, x, If(rt_is_present(s), rt_unwrap_or_self(s), Nil))
```

whose result type is the value struct `T` itself (`DrawIrCommand` at `src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl:2913` and `draw_ir_adv.spl:2964`, plus 11 other `command.? == None` / `!= None` sites in `draw_ir_adv.spl`).

1. In `src/compiler_rust/compiler/src/mir/lower/lowering_expr_ops.rs` (`lower_binary_expr`), comparing that expression against `None`/`Nil` bypassed the optional-vs-nil fast path (because `left.ty` is `T`, not a tagged optional slot) and entered `lower_if_expr`'s `copy_mixed_shared_branch` (`lowering_expr_control.rs:186`, where `then_branch` is shared and `else_branch` is `Nil`). Every `cmds[at].? == None` and `command.? == None` deep-copied `DrawIrCommand` and its nested structs via `AggregateCopy`, only to compare the fresh pointer against `3` (`Nil`).
2. In `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs` (`leaf_expr_ok`), neither `rt_is_present` on a struct param/field/index nor `exists_check(subject) == Nil` was admitted, so `site_j_keeps_entry_copy` forced an entry copy for non-`mut` readers checking `.?` on a value struct parameter/field/index.

## Fix (strictly inside `src/compiler_rust/compiler/src/mir/lower/**`)

1. `src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs`: added `MirLowerer::exists_check_value_struct_subject` matching the exact `LetIn(s, subject, If(rt_is_present(s), rt_unwrap_or_self(s), Nil))` shape for value-struct result types (excluding `Result` and float-option wrappers).
2. `src/compiler_rust/compiler/src/mir/lower/lowering_expr_ops.rs`: in `lower_binary_expr`, lowered `BinOp::Eq | BinOp::Is | BinOp::NotEq` between `exists_check_value_struct_subject` and `HirExprKind::Nil` directly to `rt_is_present(subject)` (with `UnaryOp::Not` for `Eq`/`Is`), matching `rt_is_present`'s runtime semantics (unwraps `Some`, rejects `nil`/`None`/`Err`) with zero `AggregateCopy`.
3. `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`: added `leaf_presence_arg_ok` and admitted read-only `rt_is_present` and `exists_check_value_struct_subject == Nil` in `leaf_expr_ok` so `site_j_keeps_entry_copy` skips entry copies for pure presence checks on struct parameters, fields, and builtin-indexed elements.
4. `src/compiler_rust/compiler/src/mir/lower/tests/seed_regression_tests.rs`: added `value_struct_exists_check_emits_zero_aggregate_copy` asserting 0 `AggregateCopy` and presence of `rt_is_present` for `x.? == None`, `x.? != None`, `if x.?:`, `x.sub.? == None`, `xs[i].? == None`, `xs[i].? != None`, and `opt.? == None`.

## Verification Results

1. Rust unit test (LLVM-23 release build):
   - `cargo test --manifest-path src/compiler_rust/Cargo.toml --release -p simple-compiler --features llvm --lib -- value_struct_exists_check_emits_zero_aggregate_copy`: **1 passed; 0 failed**
   - Full `mir::lower::tests::` on the same compiled lib test binary: **1089 passed; 6 failed; 2 ignored** (all 6 failures are unrelated pre-existing tests: `any_cast_to_float_decodes_through_the_runtime`, `integer_text_methods_bypass_nominal_dispatch_but_enum_methods_remain_nominal`, `compound_assign_decodes_an_untyped_rhs_result`, and 3 `object_release_tests` duplicate `mk` tests).
2. `SIMPLE_FILE_WORKERS=1 SIMPLE_LIB=src SIMPLE_JIT_SPEC_ENTRY=1 /tmp/w21a-seed-target/release/simple test test/01_unit/compiler/mir/c12_f2_seed_mir_jit_spec.spl`:
   - **6/6 PASS** (`[jit-spec-entry] ... executed on cranelift-jit: 6 passed, 0 failed, 0 skipped`)
   - `SPEC FILE VERDICT: test/01_unit/compiler/mir/c12_f2_seed_mir_jit_spec.spl outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0`
3. `SIMPLE_FILE_WORKERS=1 SIMPLE_LIB=src SIMPLE_JIT_SPEC_ENTRY=1 /tmp/w21a-seed-target/release/simple test test/05_perf/memory/draw_ir_command_frame_memory_spec.spl`:
   - **2/2 PASS** (`[jit-spec-entry] ... executed on cranelift-jit: 2 passed, 0 failed, 0 skipped`)
   - `[command-memory] kept_kb_per_frame commands_30=329 commands_120=1795` (previously `commands_30=825 commands_120=8433`, limit `< 4800 KB`)
   - `[picture-memory] kept_kb_per_frame=9` (limit `< 512 KB`)
   - `SPEC FILE VERDICT: test/05_perf/memory/draw_ir_command_frame_memory_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0`
4. Ad-hoc Cranelift JIT parity spec covering `== None`, `!= None`, `is None`, `xs[i].?`, `x.sub.?`, `Big?` (`Some`/`None`), and `if x.?:`: **1/1 PASS** (11 expectations).
