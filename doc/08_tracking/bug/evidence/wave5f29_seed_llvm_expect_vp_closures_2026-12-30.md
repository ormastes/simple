# Wave 5F-29 Evidence: Rust-Seed LLVM Expect and Module-Alias Verification-Pending Closures

- Date: `2026-12-30`
- Worktree base (`origin/release/1.0.0`): `d593fea8fcbf77b210748490fd99aa479658b86f`
- Branch: `work/close-seed-llvm-expect-vp-wave5f29-20261230`
- Host: `linux-x86_64`, `SIMPLE_FILE_WORKERS=1`, `systemd-run --user --scope -p MemoryMax=5G -p TasksMax=512`, sequential execution, zero Cargo builds, zero phased builds.
- Fresh `--release --features llvm` Rust seed binary:
  - `source_sha`: `f9a48a550f5b0a77c4407c810845ba57d43ecb4a` (from merged PR `#22330` / Wave 5F-27, ancestor of `origin/release/1.0.0`, post-`5eacd66215` and post-`b5564b5891`)
  - `sha256`: `40f1ce71eda14b9363f3c0fd716225daa52a8c28b1e134d42f27c5f5ea872854`

## Summary of Verified Closures

| Bug ID | Old Status | New Status | Reproducer Spec | Prevention Spec | Verdict |
|---|---|---|---|---|---|
| `seed_llvm_optional_expect_not_resolved_2026-12-24` | `verification_pending` | `closed` (`fixed`) | `test/01_unit/bugs/seed_llvm_optional_expect_repro_spec.spl` (2/2 PASS) | `test/01_unit/bugs/seed_llvm_optional_expect_prevention_spec.spl` (2/2 PASS) | PASS on LLVM, Cranelift, interp, strict JIT |
| `seed_native_expect_on_array_pop_undefined_rt_expect_or_trap_2026-12-24` | `verification_pending` | `closed` (`fixed`) | `test/01_unit/bugs/seed_native_expect_on_array_pop_repro_spec.spl` (2/2 PASS) | `test/01_unit/bugs/seed_native_expect_on_array_pop_prevention_spec.spl` (2/2 PASS) | PASS on Cranelift and LLVM (`core-c-bootstrap` and default) |
| `seed_native_module_alias_constructor_2026-12-22` | `verification_pending` | `closed` (`fixed`) | `test/01_unit/bugs/seed_module_alias_constructor_spec.spl` (2/2 PASS) | `test/01_unit/bugs/seed_module_alias_constructor_prevention_spec.spl` (4/4 PASS) | PASS on Cranelift and LLVM (`native-build --entry-closure`) |

## 1. `seed_llvm_optional_expect_not_resolved_2026-12-24`

Source fixes (`b5564b5891` and `5eacd66215`) lower 1-argument `expect(msg)` directly in MIR (`src/compiler_rust/compiler/src/mir/lower/lowering_expr_method.rs`) to `rt_is_some` + `rt_unwrap_or_self` + `rt_panic` without unresolved builtin method dispatch.

### Commands and Observed Outputs

1. Canonical fixture `test/fixtures/repro/rel100_c21f/seed_llvm_optional_expect_not_resolved.spl`:
   - Interpreter (`"$SEED" run ...`): stdout `0.5`, `rc=0`
   - Strict JIT (`SIMPLE_JIT_STRICT=1 "$SEED" run ...`): stdout `0.5`, `rc=0`
   - Native Cranelift (`"$SEED" compile --native --backend=cranelift ...`): `compile_rc=0`, stdout `0.5`, `run_rc=0`
   - Native LLVM (`"$SEED" compile --native --backend=llvm ...`): `compile_rc=0`, stdout `0.5`, `run_rc=0`
2. Symmetric positive and negative edge probes across interp, strict JIT, native Cranelift, and native LLVM:
   - `f64?` (`0.5`, `0.0`, `-3.25`), `Option<f64>` (`Some(1.25)`, function-returned `Some(0.5)`), `i64?` (`42`, `0`): stdout `0.5 0.0 -3.25 1.25 0.5 42 0`, `compile_rc=0`, `run_rc=0` on all 4 modes.
   - Absent `Option<f64>` (`None.expect("missing opt float none")`) and shorthand `f64?` (`None.expect("missing shorthand float")`): panic cleanly with caller message, `run_rc=1` (zero SIGSEGV) on both LLVM and Cranelift.
3. Spec runs (`SIMPLE_FILE_WORKERS=1 SIMPLE_LIB=src SIMPLE_BINARY="$SEED" "$SEED" test --mode=interpreter --assert-ran --no-session-daemon --sequential --no-db --no-cache <spec>`):
   - `test/01_unit/bugs/seed_llvm_optional_expect_repro_spec.spl`: `2/2 PASS`, `rc=0`
   - `test/01_unit/bugs/seed_llvm_optional_expect_prevention_spec.spl`: `2/2 PASS`, `rc=0`

## 2. `seed_native_expect_on_array_pop_undefined_rt_expect_or_trap_2026-12-24`

Source fixes (`b5564b5891` and `5eacd66215`, `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs` and `src/compiler_rust/compiler/src/mir/lower/lowering_expr_method.rs`) preserve array accessor element types and desugar `.expect(msg)` without referencing `rt_expect_or_trap` or unresolved `Enum.expect`.

### Commands and Observed Outputs

1. Canonical fixture `test/fixtures/repro/boot_seed/native_expect_on_array_pop.spl`:
   - Native Cranelift (default and `--runtime-bundle=core-c-bootstrap`): `compile_rc=0`, stdout `expect 3`, `run_rc=0`
   - Native LLVM (default and `--runtime-bundle=core-c-bootstrap`): `compile_rc=0`, stdout `expect 3`, `run_rc=0`
2. Decision 21 oracle `test/fixtures/compiler/seed_group2/empty_accessor/tested.spl`:
   - Native Cranelift (default and `--runtime-bundle=core-c-bootstrap`): `compile_rc=0`, full oracle output ending in `expect 3`, `run_rc=0`
   - Native LLVM (default and `--runtime-bundle=core-c-bootstrap`): `compile_rc=0`, full oracle output ending in `expect 3`, `run_rc=0`
3. Log-1 and log-2 positive/negative matrix (`native_expect_matrix.spl`, `native_expect_empty_pop.spl`, `native_expect_err_result.spl`, `native_expect_empty_pair.spl`) under interp, strict JIT, native Cranelift (`--runtime-bundle=core-c-bootstrap`), and native LLVM (`--runtime-bundle=core-c-bootstrap`):
   - Positive matrix: `compile_rc=0`, stdout `u8=3 i64=20 c1=2 c2=60 i1=99 cf=1 cl=6 cp=6 pf=11:one pl=22:two pp=22:two`, `run_rc=0` on all 4 modes.
   - Empty `[i64].pop().expect("empty int pop")`: `compile_rc=0`, `panic: empty int pop`, `run_rc=1` on all 4 modes.
   - `Result<Color, text>` `Err("bad color").expect("res color err msg")`: `compile_rc=0`, `panic: res color err msg`, `run_rc=1` on all 4 modes.
   - Empty `[Pair].last().expect("empty pair last")`: `compile_rc=0`, `panic: empty pair last`, `run_rc=1` on all 4 modes.
   - Zero `rt_expect_or_trap`, zero `Enum.expect`, zero SIGSEGV/UAF/double-free.
4. Spec runs:
   - `test/01_unit/bugs/seed_native_expect_on_array_pop_repro_spec.spl`: `2/2 PASS`, `rc=0`
   - `test/01_unit/bugs/seed_native_expect_on_array_pop_prevention_spec.spl`: `2/2 PASS`, `rc=0`
   - `test/01_unit/bugs/seed_unwrap_of_array_accessor_user_enum_repro_spec.spl`: `4/4 PASS`, `rc=0`
   - `test/01_unit/bugs/seed_unwrap_of_array_accessor_user_enum_prevention_spec.spl`: `4/4 PASS`, `rc=0`

## 3. `seed_native_module_alias_constructor_2026-12-22`

Source fixes (`c28e6b7823`, `9028e1404b`, and follow-up review commits in `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs` and `import_loader.rs`) were already merged and Rust-tested (`762 passed, 0 failed`, both `native_module_alias_constructor_*` unit tests passing in log 4). Both committed specs were extended to execute both `--backend cranelift` and `--backend llvm` directly, and verified live on the fresh `--features llvm` seed:

1. Spec runs (both Cranelift and LLVM executed directly inside the specs):
   - `test/01_unit/bugs/seed_module_alias_constructor_spec.spl`: `2/2 PASS` (`guard` on Cranelift and LLVM, `false 7`, no SIGSEGV), `rc=0`
   - `test/01_unit/bugs/seed_module_alias_constructor_prevention_spec.spl`: `4/4 PASS` (`forms` `2 5 7 10 none 3` and `taken_name` refusal on both Cranelift and LLVM), `rc=0`
2. Direct `SIMPLE_NATIVE_BUILD_RUST=1 "$SEED" native-build --entry-closure` check on canonical `det_guard` `dg.TimeState(...)` repro:
   - Cranelift: `build_rc=0`, stdout `false 7`, `run_rc=0`
   - LLVM: `build_rc=0`, stdout `false 7`, `run_rc=0`
