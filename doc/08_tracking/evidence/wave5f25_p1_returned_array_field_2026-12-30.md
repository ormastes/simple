# Wave 5F-25 Evidence: Returned Array Field Preserves Value Semantics Across Compiled Lanes

**Date:** 2026-12-30
**Base SHA:** `45a759ec5971f89aa3a99e2389cb0b9bea5c7980` (`origin/release/1.0.0`, short `45a759ec59`)
**Platform:** `linux-x86_64`
**Bug Closed:** `returned_array_field_shares_storage_when_compiled_2026-12-30` (P1, sole remaining open P1 on `origin/release/1.0.0`)
**Old Seed Baseline:** `/home/yoon/dev/simple/bin/local/simple` (sha256 `ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`)
**Rebuilt Seed Artifact Digest (SHA-256):** `4dc775cf609c7ea8164af69d5c6f2d36fe5bc7521710459904c7f76478606358` (`src/compiler_rust/target/debug/simple`)
**Stage-2 Self-Hosted Artifact Digest (SHA-256):** `a302cade03a41b4d38de11bb560657b0dcc32c20218b193dad566afdb5c65528` (`source_sha=22f83b6c195eea7b55869a98cc67b3d157056a66`, `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/simple`)

---

## Root Cause

1. **Rust Bootstrap Seed (`src/compiler_rust/compiler/src/mir/lower/`):**
   - `lowering_expr.rs` called `copy_if_value_type(reg, copy_ty)` on return leaves where `expr_is_still_held_at_return(expr)` was true. That helper only copied declared value-type structs (`copies_as_value_struct`), returning `reg` unchanged for `HirType::Array`, nested containers (`[[T]]`, `[ValueStruct]`, `Option<[T]>`, `Result<[T], E>`), `HirType::Dict`, and value-struct array/dict fields not queued in `pending_struct_array_copies`.
   - `lowering_expr_call.rs` (`copy_wrapped_struct_payload_if_shared`) only copied value structs for `Some(view.image)` / `Ok(view.image)` / `Err(view.image)` and did not isolate array/dict/container payloads when bound to a local (`val opt = Some(v.image); return opt`).
   - `lowering_stmt.rs` tracked uncopied `for` loop value-struct bindings in `uncopied_for_struct_locals` but had no equivalent tracking for uncopied `Array`/`Dict` element bindings (`for row in matrix: return row`), unconditionally removed `uncopied_shared_locals` on `Assign` (missing `out = view.image; return out`, `d = v.map; return d`, `for row in mat: out = row; return out`, and conditional overwrites `if flag: row = [7u32]; return row`), and `Let`/`LetIn` did not exclude registers already copied by `stored_array_copy` (`rt_array_copy`/`rt_dict_copy`/`__spl_copy_container_ty_*`) from `uncopied_shared_locals`.
   - `lowering_expr_async.rs` only inserted value-struct captures into `uncopied_lambda_captures`, omitting uncopied `Array`/`Dict` lambda captures.
   - `expr_is_still_held_at_return` did not recurse through `HirExprKind::Cast`.

2. **Pure-Simple MIR Lowerer (`src/compiler/50.mir/`):**
   - Already copied returned `Field` and `Index` arrays via `m6_materialize_returned_array_v1` (verified live on Stage-2 `S2` `22f83b6c19` producing `before=1 now=9` under `MALLOC_PERTURB_=170`), but `m6_return_expr_needs_array_copy_v1` returned `false` for container/optional extractor method calls (`unwrap`, `expect`, `unwrap_err`, `unwrap_or`, `unwrap_or_else`, and built-in container `first`/`last`/`get`/`at`), and `m6_materialize_returned_array_v1` did not isolate returned shared `Dict` fields while preserving zero-clone ownership for fresh local `Dict` bindings.

---

## Fix Summary

### Rust Bootstrap Seed
1. **`src/compiler_rust/compiler/src/mir/lower/lowering_core.rs` & `stored_array_copy.rs`**:
   - Added `uncopied_for_array_locals: HashSet<usize>` (initialized in both constructors and cleared in `lower_function`).
   - Updated `expr_is_still_held_at_return` to include `uncopied_for_array_locals` and recurse through `HirExprKind::Cast`.
   - Added `copy_returned_value_if_needed(src, ty)`: deep-copies value structs plus their `value_struct_array_paths` (without double-copying `pending_struct_array_copies`), deep-copies arrays (`[[T]]`, `[ValueStruct]`, `[Dict]`, flat `[T]`) via `copy_array_container_with_depth` / `copy_container_value_with_depth`, copies `Dict` via `rt_dict_copy`, and deep-copies container/value-struct-bearing `Option`, `Result`, and `Tuple` returns, guarded by idempotent `is_array_copy_reg`, never copying raw `TypeId::ANY` and keeping non-`mut` array params copy-free.
2. **`src/compiler_rust/compiler/src/mir/lower/lowering_expr.rs`**:
   - Replaced `self.copy_if_value_type(reg, copy_ty)?` with `self.copy_returned_value_if_needed(reg, copy_ty)?` at return leaves.
3. **`src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs`**:
   - Updated `copy_wrapped_struct_payload_if_shared` to call `copy_returned_value_if_needed(value, arg_ty)` when `(call_is_return_value || is_option_or_result) && self.expr_is_still_held_at_return(arg_expr)`, isolating both tail and local-bound `Some(v.image)` / `Ok(v.image)` / `Err(v.image)` while keeping user carrier enums zero-copy.
4. **`src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs` & `lowering_expr_control.rs` & `lowering_expr_async.rs`**:
   - Populated/scoped `uncopied_for_array_locals` for `Array`/`Dict` `for` loop bindings.
   - Updated `Assign` to taint `uncopied_shared_locals` when assigning an uncopied shared place (`out = v.image`, `d = v.map`, `out = row`) and kept `uncopied_shared_locals`/`uncopied_for_array_locals` monotonic (may-alias) across conditional overwrites (`if flag: row = [7u32]; return row`, `if flag: d = {"z": 0}; return d`) while respecting `transfer_source_local`.
   - Extended `is_array_copy_reg` (`pub(super)`) to recognize `rt_array_copy`, `rt_dict_copy`, and outlined `__spl_copy_container_ty_*` helpers, and guarded `uncopied_shared_locals` insertion in `Let`/`LetIn` with `!self.is_array_copy_reg(...)?` so `val x = view.image; return x` emits strictly 1 total copy.
   - Tracked uncopied `Array`/`Dict` lambda captures in `uncopied_lambda_captures` while excluding captures already entry-copied by `snapshot_captured_arrays`.

### Pure-Simple MIR Lowerer (body-only edits, `version_bump_required: 0`)
1. **`src/compiler/50.mir/mir_lowering_stmts.spl` & `_MirLoweringStmts/assignments_v1.spl`**:
   - Tracked fresh and copied `Dict` locals in `m6_owned_local_array_syms` (matching array ownership rules) and invalidated `m6_owned_local_array_syms` on uncopied shared reassignment in `lower_assign_var`, ensuring fresh local `Dict` returns (`var d = {}; d["a"] = 42; d`) emit zero `rt_dict_keys` clone calls and zero leaks.
2. **`src/compiler/50.mir/_MirLoweringStmts/value_copy_resources_v1.spl`**:
   - Tightened `m6_return_expr_needs_array_copy_v1` so optional/result extractors (`unwrap`, `expect`, `unwrap_err`, `unwrap_or`, `unwrap_or_else`) return `true`, container extractors (`first`, `last`, `get`, `at`) return `true` only when the receiver has a built-in container/optional/result type (never double-copying user class methods like `store.get()`), and `DictLit` plus fresh-producing builtins return `false`.
   - Extended `m6_materialize_returned_array_v1` to clone returned shared `Dict` values via `m6_guarded_clone_dict_word_v1`.
3. **`src/compiler/50.mir/_MirLowering/function_lowering.spl` & `src/compiler/50.mir/_MirLoweringExpr/expr_index_return_match_v1.spl`**:
   - Routed `HirTypeKind.Dict(_, _)` (and `runtime_dict_locals`) return values through `m6_materialize_returned_array_v1`.

---

## Verification (RED -> GREEN)

### 1. Reproducer Fixture (`test/fixtures/repro/value_semantics/returned_array_field.spl`)
- **RED (Old Seed JIT, `ce16b73b857f...`):**
  - `SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple run test/fixtures/repro/value_semantics/returned_array_field.spl` -> `before=9 now=9`
- **GREEN (Rebuilt Seed JIT, `4dc775cf609c...`):**
  - `SIMPLE_LIB=src src/compiler_rust/target/debug/simple run test/fixtures/repro/value_semantics/returned_array_field.spl` -> `before=1 now=9`
- **GREEN (Stage-2 Self-Hosted LLVM AOT Native, `a302cade03a4...`, `source_sha=22f83b6c195eea7b55869a98cc67b3d157056a66`):**
  - `SIMPLE_LIB=src SIMPLE_FILE_WORKERS=1 /home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/simple native-build --backend llvm --entry test/fixtures/repro/value_semantics/returned_array_field.spl -o /tmp/wave5f25_s2_test/returned_array_field_s2`
  - `MALLOC_PERTURB_=170 /tmp/wave5f25_s2_test/returned_array_field_s2` -> `before=1 now=9`

### 2. Rust Seed Integration and Unit Suites
- `seed_returned_array_field_copy`: **4/4 PASS** (exact fixture on interpreter, Cranelift JIT, and Cranelift native; implicit/explicit returns of `self.items`, `obj.items`, `a.b.items`, `xs[i]`, globals `[u32]`/`[u8]`/`[i64]`/`[f64]`/`[text]`, `if`/`match`, `Some`/`Ok`/`Err`, closures, `for row in matrix: return row`, `struct S { items: [u32] }`, `Dict` field `self.map`; MIR copy-count assertions: `image_of=1`, `image_via_local=1`, `fresh_local=0`, `branch_only_shared=1`; plus P1-2/P1-3 repros across interp/JIT/native: `out = v.image`, `d = v.map`, `for row in mat: out = row`, conditional `if flag: row = [7u32]; return row`, `if flag: d = {"z": 0}; return d`, `[[u32]]`, `[Pt]`, `Option<[u32]>`, `Result<[u32], text>`, `val opt = Some(v.image); return opt`, `val r = Ok(v.image); return r`).
- `mir_escape_alias_hoist`: **8/8 PASS** (including `todo_1001_linear_hp_loop_keeps_zero_array_copies`).
- `seed_struct_copy_and_dict_key_marker`: **3/3 PASS**.
- `self_reassign_call_copy_count`: **10/10 PASS**.
- `stored_array_values`: **23/23 PASS**.
- `stored_array_arg_passed_twice`: **11/11 PASS**.
- `stored_array_mut_push_aliasing`: **10/10 PASS**.
- `value_struct_param_escape_copy`: **13/13 PASS**.
- `--lib array_release`: **ALL PASS**.
- `--lib stored_array_copy`: **122/122 PASS** (2 ignored).

### 3. Simple Reproducer & Prevention Specs (Host Seed JIT, Host Seed Interpreter, and Pure-Simple LLVM AOT under `M_PERTURB=165`)
- `test/01_unit/compiler/mir/returned_array_field_copy_repro_spec.spl`:
  - Rebuilt seed JIT + Pure-Simple LLVM AOT (`native_program_output`): **2/2 PASS** (`before=1 now=9`).
  - Rebuilt seed interpreter + Pure-Simple LLVM AOT (`native_program_output`): **2/2 PASS**.
- `test/01_unit/compiler/mir/returned_array_field_copy_prevention_spec.spl`:
  - Rebuilt seed JIT + Pure-Simple LLVM AOT (`native_program_output` under `M_PERTURB=165`, including `opt.unwrap()`, `Dict` field return, `Some(self.image)`, `for row in matrix`, nested `self.inner.image`, `if`/`match`, 1000-iteration stress loop, plus non-vacuous LLVM IR check asserting `fresh_local_dict` emits `rt_dict_new` with ZERO `rt_dict_keys`, `Store.get_map` emits `rt_dict_keys`, and user `forward_store_get` emits ZERO extra `rt_array_copy`/`rt_array_new`): **3/3 PASS**.
  - Rebuilt seed interpreter + Pure-Simple LLVM AOT: **3/3 PASS**.

### 4. Carbon Library Version Check
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: `version_bump_required: 0`, `PASS — 16 pack(s) verified (rebuild=1 relink_only=0, 0 cycles, versions valid)`.
