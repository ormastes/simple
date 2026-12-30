# Lane W2-SEED-STRUCT-COPY-P1 Evidence Receipt (2026-12-27)

- **Lane:** `W2-SEED-STRUCT-COPY-P1`
- **Branch:** `work/rel100-w2-seed-struct-copy-p1-20261227` (base `origin/release/1.0.0` @ `786d0f2ae0`)
- **Host / Environment:** `linux_x86_64`
- **Tooling:**
  - Rust seed binary (audit/repro/spec harness only): `/home/yoon/dev/simple/bin/local/simple` (SHA-256 `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`, build-commit `618a4fe0f87656663c2206926590f6336f946b6f`)
  - C compiler (selfcheck): Ubuntu `clang` `23.1.9` (`scripts/setup/llvm-toolchain-env.shs`)
  - Rust compiler tests: `CARGO_BUILD_JOBS=4 CARGO_TARGET_DIR=/tmp/w2_seedcopy_target cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler ...` (cleaned up after run)
- **Source / Shard Edits Made:** None to `src/compiler_rust/**`, `src/runtime/**`, `doc/08_tracking/bug/bug_db.sdn`, or `doc/08_tracking/bug/db/*.sdn` (single-writer rule + mandatory upstream safety constraint).

---

## Summary Matrix

| Bug ID | Canonical Shard Status | Root Cause Present on `786d0f2ae0`? | Upstream Blocker Status | Recommended Disposition |
|---|---|---|---|---|
| `seed_native_struct_copy_lost_when_type_not_imported_2026-12-25` | `blocked` (P1) | Yes (`lowering_core.rs:1956-1965`, `5237`) | **Unmet** (`dict_struct_key_identity_keyed_copied_key_misses_2026-09-13` `open`, `todo #1221` `blocked`) | **STAYS BLOCKED** |
| `seed_returned_struct_field_is_not_copied_2026-12-25` | `blocked` (P1) | Yes (`lowering_stmt.rs:2038-2114`, `lowering_core.rs:6524-6537`) | **Unmet** (`dict_struct_key_identity_keyed_copied_key_misses_2026-09-13` `open`, `todo #1221` `blocked`) | **STAYS BLOCKED** |
| `seed_struct_in_list_tuple_or_optional_is_not_copied_2026-12-25` | `blocked` (P1) | Yes (`lowering_expr_collection.rs:15-88,513-526`, `lowering_expr_call.rs:1720-1737`, `lowering_expr_method.rs:1080-1096`, `lowering_expr_builtin.rs:411-660`) | **Unmet** (`dict_struct_key_identity_keyed_copied_key_misses_2026-09-13` `open`, `todo #1221` `blocked`) | **STAYS BLOCKED** |

---

## Shared Upstream Safety Gate Audit (`origin/release/1.0.0` @ `786d0f2ae0`)

All three canonical shards enforce the same hard landing constraint:

> *"The repair makes more copies, and a native program of the seed finds a struct dictionary key by address (`dict_struct_key_identity_keyed_copied_key_misses_2026-09-13`). So it lands, and goes into a Stage 2 seed, only together with the repair of struct dictionary keys."*

Fresh source and runtime verification on `786d0f2ae0` confirms every part of that blocker remains open:

1. **Upstream bug & todo still open/blocked:**
   - `doc/08_tracking/bug/db/dict_struct_key_identity_keyed_copied_key_misses_2026-09-13.sdn`: status `open`, blocker `blk_native_struct_marker`.
   - `doc/08_tracking/todo/todo_db.sdn` line 958 (`#1221`): status `blocked` — requires a coordinated cross-backend struct-only marker on struct allocations and struct copies across C runtime, seed Cranelift/LLVM, and pure-Simple compiler backends.
2. **C runtime remains intentionally identity-keyed for raw struct/class blocks:**
   - `src/runtime/runtime_native.c:17837-17852` (`rt_core_dict_hash`): returns `rt_core_dict_mix((uint64_t)k)` for raw heap blocks because neither `rt_alloc` nor `rt_struct_alloc_typed` (`src/runtime/runtime_native.c:11225-11232`) encodes a struct-vs-class kind bit; hashing by value without a struct-only marker would merge distinct field-equal class objects.
   - Fresh `clang` 23.1.9 build & run of `src/runtime/test/rt_dict_struct_key_hash_selfcheck.c` linked with `src/runtime/runtime_native.c`:
     ```text
     P0 int key control                                       PASS
     C1 two field-equal class objects stay two entries        PASS
     C2 each object finds its own entry                       PASS
     C3 mutated class key stays reachable                     PASS
     G1 struct copy lookup (known gap, not asserted)          miss
     G2 insert via struct copy (known gap, not asserted)      len=2
     RESULT: PASS (0 failure(s))
     ```
3. **Seed Cranelift & LLVM backends lack native AOT value-struct layout registration and a struct-vs-class marker:**
   - `src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs:1351-1365` (`compile_struct_init`) and `:1478-1492` (`emit_aggregate_block_copy`): allocate both structs and classes identically via `rt_struct_alloc_typed(size, type_id)` (name hash only, no struct-vs-class bit) or untyped `rt_alloc`.
   - `src/compiler_rust/compiler/src/codegen/common_backend.rs:3682-3749` (`register_jit_value_struct_layouts`): registers `ValueStructLayout` in the Rust runtime only for JIT execution, not native Cranelift/LLVM AOT outputs.
   - `src/compiler_rust/compiler/src/codegen/llvm/functions/objects.rs:42-60`: mirrors the same `rt_struct_alloc_typed` / `rt_alloc` allocation with no struct-vs-class marker or AOT layout registration.
4. **Pure-Simple compiler has zero `rt_struct_alloc_typed` callers:**
   - `grep -rn "rt_struct_alloc_typed" src/compiler/` returns zero matches (exit 1).
5. **Direct Stage-2 SEGV precedent pinned in Rust tests:**
   - `src/compiler_rust/compiler/tests/for_dict_keys_struct_key_no_copy.rs` documents and guards against adding `AggregateCopy` to struct values before native dict struct-key hashing is fixed (prior extra copies caused Stage-2 `SIGSEGV` in `mir_unproven_call_origin_sites_v1`).
6. **Bootstrap-only seed safety:**
   - Per `.claude/rules/bootstrap.md` and active release bootstrap discipline, `src/compiler_rust/` is bootstrap-only; landing uncoordinated copy-widening edits in the Rust seed without `todo #1221` + `dict_struct_key_identity_keyed_copied_key_misses_2026-09-13` risks silently breaking native seed-built Stage-2 compiler binaries.

---

## 1. `seed_native_struct_copy_lost_when_type_not_imported_2026-12-25`

- **Canonical Shard:** `doc/08_tracking/bug/db/seed_native_struct_copy_lost_when_type_not_imported_2026-12-25.sdn` (`P1`, `blocked`)
- **Recommended Disposition:** **STAYS BLOCKED** (on `blk_dict_struct_key` / `blk_todo_1221_struct_marker`)

### Source Audit (`786d0f2ae0`)

- `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs:1956-1965`: `MirLowerer::copies_as_value_struct` checks `self.type_value_kinds.get(name) == Some(&true)`.
- `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs:5237` and `:5518`: `self.type_value_kinds` is populated solely from `hir.type_value_kinds.clone()`, which only records types declared or imported in the current module.
- `src/compiler_rust/compiler/src/hir/lower/lowerer.rs:97-105` & `src/compiler_rust/compiler/src/pipeline/native_project/imports.rs:949,1594,1660,2173`: `BorrowedParams.value_kinds` already holds the project-wide unambiguous struct/class map and is consulted for `&mut` call writebacks at `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs:2222`, confirming the fix path is well-understood and ready once the upstream dict struct-key blocker lands.
- Left `lowering_core.rs` untouched per explicit shard safety constraint.

### Passing Verification Paths (`>= 2` distinct existing `_spec.spl` + Rust tests)

- Existing `_spec.spl` (`--mode=interpreter --no-session-daemon`):
  1. `test/01_unit/lib/common/dict_struct_key_structural_identity_spec.spl` — **6/6 PASS**
  2. `test/01_unit/compiler/semantics/value_struct_layout_spec.spl` — **31/31 PASS**
  3. `test/01_unit/compiler/50.mir/for_loop_struct_copy_elision_spec.spl` — **7/7 PASS**
- Rust seed integration tests (`simple-compiler`):
  - `src/compiler_rust/compiler/tests/for_dict_keys_struct_key_no_copy.rs` — **4/4 PASS**
  - `src/compiler_rust/compiler/tests/value_struct_copy_guard_and_elision.rs` — **16/16 PASS**
- C runtime blocker selfcheck:
  - `src/runtime/test/rt_dict_struct_key_hash_selfcheck.c` — **PASS (P0/C1-C3 PASS; G1=miss, G2=len=2)**

---

## 2. `seed_returned_struct_field_is_not_copied_2026-12-25`

- **Canonical Shard:** `doc/08_tracking/bug/db/seed_returned_struct_field_is_not_copied_2026-12-25.sdn` (`P1`, `blocked`)
- **Recommended Disposition:** **STAYS BLOCKED** (on `blk_struct_dict_key_identity` / `blk_todo_1221_struct_marker`)

### Source Audit & Live Repro (`786d0f2ae0`)

- Explicit `return` (`src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs:2038-2114`) lowers `v`, applies scalar boxing/unboxing, runs exit contracts/drops, and sets `Terminator::Return(ret_reg)` without calling `copy_if_value_type` for held struct places (`self.d`, `self.list[i]`, `b.d`, globals, dict values, loop vars, optional payloads).
- Implicit tail return (`src/compiler_rust/compiler/src/mir/lower/lowering_core.rs:6524-6537`) sets `Terminator::Return(Some(vreg))` directly from `self.last_expr_value` without copying held scalar-only value structs. (Note: structs with array fields are handled separately by `stored_array_copy` as verified by `value_struct_copy_paths::case4_class_getter_returning_self_field_isolates_mutations`.)
- **Live reproduction (`linux_x86_64`, `/home/yoon/dev/simple/bin/local/simple`):**
  - Repro (`struct D: n: i64`, `class B: d: D`, `fn get() -> D: self.d`, `var x = b.get(); x.n = 9; print "{b.d.n} {x.n}"`):
    - `--mode=interpreter`: `1 9`
    - `--mode=jit`: `9 9` (reproduced live)
- Left `lowering_core.rs` and `lowering_stmt.rs` untouched per explicit shard safety constraint.

### Passing Verification Paths (`>= 2` distinct existing `_spec.spl` + Rust tests)

- Existing `_spec.spl` (`--mode=interpreter --no-session-daemon`):
  1. `test/03_system/compiler/value_struct_shared_array_field_spec.spl` — **15/15 PASS**
  2. `test/01_unit/compiler/backend/value_struct_put_back_no_copy_jit_spec.spl` — **6/6 PASS**
  3. `test/01_unit/lib/common/dict_native_shape_differential_spec.spl` — **6/6 PASS**
- Rust seed integration tests (`simple-compiler`):
  - `src/compiler_rust/compiler/tests/value_struct_copy_paths.rs` — **9/9 PASS**
  - `src/compiler_rust/compiler/tests/value_struct_copy_guard_and_elision.rs` — **16/16 PASS**
- C runtime blocker selfcheck:
  - `src/runtime/test/rt_dict_struct_key_hash_selfcheck.c` — **PASS (P0/C1-C3 PASS; G1=miss, G2=len=2)**

---

## 3. `seed_struct_in_list_tuple_or_optional_is_not_copied_2026-12-25`

- **Canonical Shard:** `doc/08_tracking/bug/db/seed_struct_in_list_tuple_or_optional_is_not_copied_2026-12-25.sdn` (`P1`, `blocked`)
- **Recommended Disposition:** **STAYS BLOCKED** (on `blk_struct_dict_key_identity` / `blk_todo_1221_struct_marker`)

### Source Audit & Live Repro (`786d0f2ae0`)

- **List literal:** `src/compiler_rust/compiler/src/mir/lower/lowering_expr_collection.rs:513-526` copies an element only when `array_literal_dup_place(elements, elem_index)` (same place repeated in the literal) or `self.struct_array_copies.contains_key(...)` (planned for private array-field buffers). Single-mention scalar-only struct places (`val q = [p]`) are intentionally stored without copying.
- **Tuple literal:** `src/compiler_rust/compiler/src/mir/lower/lowering_expr_collection.rs:15-88` (`lower_tuple_expr`) boxes primitive scalars and pushes non-scalar elements verbatim (`elem_regs.push(reg)` at line 77) into `MirInst::TupleLit` with no `copy_if_value_type`.
- **Optional wrap & extraction:**
  - `Some(p)` (`src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs:1720-1737`) emits `MirInst::EnumWith { payload: payload_reg, .. }` without calling `copy_if_value_type`.
  - `opt.unwrap()` (`src/compiler_rust/compiler/src/mir/lower/lowering_expr_method.rs:1080-1096`) and `rt_enum_payload` / `rt_unwrap_or_trap` / `rt_unwrap_or_self` (`src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs:411-660`) return the raw payload register for non-primitive types without copying value structs.
- **Live reproduction (`linux_x86_64`, `/home/yoon/dev/simple/bin/local/simple`):**
  - Repro (`val q = [p]`, `val t = (p2, 1)`, `val opt = Some(p3); p3.a = 9; var u = opt.unwrap(); u.a = 5`):
    - `--mode=interpreter`: `list=1,9 tuple=1,9 opt=1,9,5`
    - `--mode=jit`: `list=9,9 tuple=9,9 opt=5,5,5` (reproduced live across list, tuple, and optional)
- Left `lowering_expr_collection.rs`, `lowering_expr_call.rs`, `lowering_expr_method.rs`, and `lowering_expr_builtin.rs` untouched per explicit shard safety constraint.

### Passing Verification Paths (`>= 2` distinct existing `_spec.spl` + Rust tests)

- Existing `_spec.spl` (`--mode=interpreter --no-session-daemon`):
  1. `test/03_system/compiler/value_struct_container_field_alias_spec.spl` — **3/3 PASS**
  2. `test/01_unit/compiler/mir/value_struct_none_sentinel_copy_spec.spl` — **2/2 PASS**
  3. `test/01_unit/compiler/runtime/dict_struct_key_shapes_spec.spl` — **3/3 PASS**
- Rust seed integration tests (`simple-compiler`):
  - `src/compiler_rust/compiler/tests/optional_aggregate_copy_jit.rs` — **2/2 PASS**
  - `src/compiler_rust/compiler/tests/value_struct_container_field_alias.rs` — **7/7 PASS**
  - `src/compiler_rust/compiler/tests/value_struct_copy_paths.rs` — **9/9 PASS**
- C runtime blocker selfcheck:
  - `src/runtime/test/rt_dict_struct_key_hash_selfcheck.c` — **PASS (P0/C1-C3 PASS; G1=miss, G2=len=2)**

---

## Aggregate Test Pass Summary

- **Simple specs (`9` distinct existing `_spec.spl` files, `--mode=interpreter --no-session-daemon`):** **79/79 PASS (0 failed)**
  1. `test/01_unit/lib/common/dict_struct_key_structural_identity_spec.spl` — 6/6 PASS
  2. `test/01_unit/lib/common/dict_native_shape_differential_spec.spl` — 6/6 PASS
  3. `test/01_unit/compiler/runtime/dict_struct_key_shapes_spec.spl` — 3/3 PASS
  4. `test/01_unit/compiler/mir/value_struct_none_sentinel_copy_spec.spl` — 2/2 PASS
  5. `test/01_unit/compiler/backend/value_struct_put_back_no_copy_jit_spec.spl` — 6/6 PASS
  6. `test/03_system/compiler/value_struct_shared_array_field_spec.spl` — 15/15 PASS
  7. `test/03_system/compiler/value_struct_container_field_alias_spec.spl` — 3/3 PASS
  8. `test/01_unit/compiler/semantics/value_struct_layout_spec.spl` — 31/31 PASS
  9. `test/01_unit/compiler/50.mir/for_loop_struct_copy_elision_spec.spl` — 7/7 PASS
- **Rust seed integration tests (`5` test suites, `simple-compiler`):** **38/38 PASS (0 failed)**
  1. `for_dict_keys_struct_key_no_copy` — 4/4 PASS
  2. `optional_aggregate_copy_jit` — 2/2 PASS
  3. `value_struct_copy_paths` — 9/9 PASS
  4. `value_struct_container_field_alias` — 7/7 PASS
  5. `value_struct_copy_guard_and_elision` — 16/16 PASS
- **C runtime selfcheck (`1` binary, `clang` 23.1.9):** **4/4 asserted checks PASS** (`P0`, `C1`, `C2`, `C3`), **2/2 known-gap rows confirmed open** (`G1=miss`, `G2=len=2`).

## Next Steps to Unblock All 3 Bugs

1. Land `todo #1221` + `dict_struct_key_identity_keyed_copied_key_misses_2026-09-13` via a coordinated cross-backend PR covering `src/runtime/runtime_native.c`, seed Cranelift/LLVM codegen, and pure-Simple `src/compiler/` so value structs carry a struct-only marker on both allocations and copies while class objects remain identity-keyed.
2. Promote `G1`/`G2` in `src/runtime/test/rt_dict_struct_key_hash_selfcheck.c` to asserted PASS rows.
3. Land all three Rust seed struct-copy fixes together in one coordinated seed PR and verify through a Stage-2 bootstrap build.
