# Frozen stage2 lowers a .? presence VALUE as unwrap-or-nil-sentinel (nil mold_path -> has_mold=true -> unwrap panic)

- **ID:** stage2_dotq_presence_value_is_nil_sentinel_2026-11-03
- **Priority:** P1 (phase 3: the stage3 hello build dies in the link step with panic: called .unwrap() on a nil Option)
- **Status:** fix-implemented-verification-pending (`mold.spl` workaround removed; Stage-2 `9320c88e` LLVM & Cranelift pass `P_BUG2_PASS`; `simple-seed-tip` `dotq_bool_slot_presence_spec` still fails 6/7 at `FlagHolder(flag: mp.?)` because Rust seed `collections.rs` `Expr::StructInit` lacks `present_value_as_bool_arg`, and Stage-3 native verification remains pending).

## Verification Update (2026-12-17, `carbon-p1d-verify`, `linux_aarch64`)

- Stage-2 `9320c88e` LLVM & Cranelift (`--runtime-bundle core-c-bootstrap`): `BUILD_RC=0`, `P_BUG2_PASS lp=none/lld/mold fh=false/true rb=false/true`, `RUN_RC=0`.
- `simple-seed-tip` (`--mode=interpreter`): `dotq_value_local_binding_spec.spl` `5/5`, `exists_check_bool_payload_compare_spec.spl` `10/10`, `exists_check_presence_regression_spec.spl` `7/7`, `dotq_cross_engine_parity_spec.spl` `21/21`, `dotq_jit_interp_parity_spec.spl` `2/2` PASS; `dotq_bool_slot_presence_spec.spl` `6/7` (`1 failed`: `"bool struct literal field takes presence"` `FlagHolder(flag: mp.?)` -> `expected nil to equal false`).
- Blocked on Rust seed rebuild (`src/compiler_rust/compiler/src/interpreter/expr/collections.rs:142-227`) + Stage-3 native verification.

## Symptom
Stage3 hello build (HIR cache off, MIR/env/promote patches applied) compiles the object, enters phase=link
and the worker exits 1 with panic: called .unwrap() on a nil Option. Exit-time stack (fable_exit shim):
t_panic <- compiler.backend.linker.mold.find_linker_path+0x245.

## Root cause (NEW object aot-fc2181..., stage2 ef0681fc0e1)
link_engine_policy("", false, mold_path.?, lld_path.?) is lowered as

`
if rt_is_some(mold_path): t = rt_unwrap_or_self(mold_path) else: t = 3   ; 3 = RT_NIL sentinel
has_mold = (uint8) t                                                       ; movzbl -> bool param
`

so a nil mold_path (no mold on Windows) arrives as has_mold = 3 (true), the policy answers "mold",
and mold_path.unwrap() panics. if x.?: in statement position lowers through t_is_some correctly;
only the .? used as a VALUE argument is wrong.

## Workaround
al has_mold: bool = mold_path != nil / al has_lld: bool = lld_path != nil passed to the policy.
Link-level interim (not landed): the two movq  sentinel stores patched to $0 in a copy of the object
(s3_fable9.exe).

## Removal condition
A stage2 that lowers .? in value position to a presence bool (rt_is_present / rt_is_some).

## Seed-interpreter lane evidence (2026-11-04)

The seed interpreter fix is already in source: `present_value_as_bool_arg`
(`src/compiler_rust/compiler/src/interpreter_call/core/arg_binding.rs:155`) is applied to
`bool`-declared locals/consts/statics in `src/compiler_rust/compiler/src/interpreter/node_exec.rs:53`
(commit 441412706aa). A `bool`-declared binding takes `.?` presence (Nil -> false, Option -> Some?, other -> true);
untyped `.?` keeps `T?` per the syntax guide. No nil acceptance is widened.

- RED: `test/01_unit/language/dotq_value_local_binding_spec.spl` on a seed binary built before that commit
  (`cargo-rel100/simple-rel`): 5 total, 2 passed, 3 failed ("expected nil to equal false", "expected 1 to equal true",
  "expected 0 to equal true").
- GREEN: seed rebuilt from this tree (`cargo-seed-dotq/release/simple`): 5 total, 5 passed, 0 failed.
- The failures were a stale binary, not a remaining source defect. The native/stage2 value-position lowering
  (separate defect above) still awaits a stage3 rebuild; this record stays open for that.


## Verification Update (2026-12-17, `carb3-L1`, `linux_aarch64`, `verification_pending`)

- **Code SHA:** `b45c6ba7d06`
- `SEED` (`7822808ad2d75b96`):
  - `test/01_unit/language/dotq_value_local_binding_spec.spl`: `5/5 PASS`
  - `test/01_unit/compiler/50.mir/dotq_bool_slot_presence_spec.spl`: `6/7` (`1 failed`: `"bool struct literal field takes presence"` `FlagHolder(flag: mp.?)` -> `expected nil to equal false`; Rust seed `node_exec.rs:311` `coerce_to_declared_field_of` only runs unsigned/float coercion without `coerce_let_value`/`present_value_as_bool_arg`, and `collections.rs:142-227` `Expr::StructInit` omits `present_value_as_bool_arg`).
- `STAGE2` (`519d0a7279b1`, pin `805680411c35`):
  - `test/fixtures/repro/verify_sweep2/b00_dotq.spl` (`native-build` + run): `PASS dotq` (`rc=0`).
- **Status:** remains `verification_pending` (`blk_seed_struct_init_dotq`, `blk_stage3_dotq_native`).


## Rust Seed Source Fix Update (2026-12-18, `carb4-L1`, `linux_aarch64`, `verification_pending`)

- **Fix Commit:** `3bf3798359f` (`work/carbon-fix-w4-L1-20261218`)
- **Changes:**
  - `src/compiler_rust/compiler/src/interpreter/node_exec.rs`: added `coerce_field_value`, `coerce_to_declared_field_init_of`, `coerce_to_declared_field_init`, and `coerce_store_at_place_init` so `bool`-declared fields coerce `.?` (`Expr::ExistsCheck`) presence via `present_value_as_bool_arg` (`nil -> false`, `Some/present -> true`) and explicit `nil`/`Option` initializers/assignments match `coerce_let_value`, while leaving non-`bool` fields, `Option<...>` fields, and omitted undefaulted `class` `nil`-fill untouched.
  - `src/compiler_rust/compiler/src/interpreter_call/core/class_instantiation.rs`: routed `instantiate_class_with_def` field defaults, named args, and positional args through `coerce_to_declared_field_init_of`.
  - `src/compiler_rust/compiler/src/interpreter/expr/collections.rs`: routed `Expr::StructInit` field defaults and explicit fields through `coerce_to_declared_field_init_of`.
  - `src/compiler_rust/compiler/tests/dotq_struct_field_presence_interp.rs`: added 5 integration tests covering paren construction, brace-form `Expr::StructInit` + spread, field defaults + assignment, non-`bool`/`Option` preservation, and omitted `class` `nil`-fill.
- **Observed Test Results:**
  - `cargo test -p simple-compiler --test dotq_struct_field_presence_interp`: `5 passed; 0 failed`
  - `cargo test -p simple-compiler --test bool_parameter_literal_admission`: `4 passed; 0 failed`
  - `cargo test -p simple-compiler --test exists_check_bool_compare_jit`: `2 passed; 0 failed`
  - `cargo test -p simple-compiler --test exists_check_nested_option_interp`: `2 passed; 0 failed`
  - `cargo test -p simple-compiler --test interpreter_constructor_test`: `13 passed; 0 failed`
  - `cargo test -p simple-compiler --test optional_call_argument`: `17 passed; 0 failed`
  - Host `SEED` (`7822808ad2d75b96`, pre-fix binary): `test/01_unit/compiler/50.mir/dotq_bool_slot_presence_spec.spl` ran `6/7` (`1 failed` at `FlagHolder(flag: mp.?)`). Full `simple-driver --bin simple` debug binary build timed out at `180s` in cargo, so host `bin/local/simple` binary rebuild and Stage-3 native verification remain pending.
- **Status:** remains `verification_pending` (`blk_seed_struct_init_dotq`: `"seed source fixed in 3bf3798359f; rebuild host bin/local/simple + Stage-3 native pending"`, `blk_stage3_dotq_native`).
