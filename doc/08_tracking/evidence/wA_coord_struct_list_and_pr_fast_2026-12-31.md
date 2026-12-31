# Wave A Coordinator Evidence (2026-12-31)

- **Branch / Base:** `release/1.0.0` (`43c52af37f`)
- **Host:** `linux_x86_64`
- **Bootstrap Seed:** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple` (`sha256=c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)

## 1. P1 `struct_read_from_list_shares_with_its_place_2026-12-31` (`open -> verification_pending`)
- **Root causes fixed:**
  - **Form (a)** (`fn entry(p: Names) -> Item: p.values[2]` and explicit `return p.values[2]`): `function_lowering.spl` and `expr_index_return_match_v1.spl` called `maybe_copy_struct_value(..., allow_container_record_copy: false)` (default), causing `runtime_container_ok` to decline copying `rt_array_get` (`is_runtime_value_local == true`) struct words. Enabled `allow_container_record_copy = true`.
  - **Form (b)** (`Hold(it: b.values[1])` and `OptHold(it: items[1])`): `switch_try_construct_v1.spl` called `maybe_copy_struct_value(..., allow_container_record_copy: false)`. Enabled `allow_container_record_copy = true` for both plain and optional struct constructor fields.
  - **Form (c)** (`[p.values[1], p.values[1], p.values[2]]`): `returned_struct_free_arrays_v1.spl` set `allow_container_copy = (not is_dup) and ...`, blocking container-record copy on duplicate list-element mentions. Fixed to `is_dup or (struct_copy_enabled and not self.m6_in_pointer_identity_context_v1())`.
  - **Form (e)** (`struct Node: num: i64; kids: [Node]`): `copy_chain.contains(layout)` skipped copying elements of self-referential / mutually recursive value structs. Added lazy module-local recursive deep-copy thunk emission (`define_struct_copy_thunk_v1` / `emit_recursive_struct_copy_call_v1` in `value_copy_resources_v1.spl`, mirroring `enum_payload_structural_eq_v1.spl`) and wired it at `m6_deep_clone_array_element_word_v1`, `m6_deep_clone_struct_field_value_v1`, and `copy_optional_struct_handle_v1`.
- **Verification (native LLVM via `native_program_output` + regressions):**
  - `test/01_unit/compiler/mir/struct_read_from_list_shares_repro_spec.spl`: **1/1 PASS** (`a=0,1,2,3,4,`, `a_ret=0,1,2,3,4,`, `a_p=1,2,3`, `b=0,1,2,3,4,`, `c=21,1,2,|src=0,1,2,3,4,`, `d=1`, `e=1,2|res=50,51`).
  - `test/01_unit/compiler/mir/struct_read_from_list_shares_prevention_spec.spl`: **1/1 PASS** (`tree3=1,2,3,4|copy=90,91,92,93`, `empty=7|copy=90`, `mutual=10,11,12|res=80,81,82`, `opt_ctor=6|hold=77`, `class_ref=55`).
  - `test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl`: **12/12 PASS**.
  - `test/01_unit/compiler/mir/native_struct_option_field_copy_repro_spec.spl`: **2/2 PASS**.
  - `test/01_unit/compiler/mir/native_struct_option_field_copy_prevention_spec.spl`: **1/1 PASS**.
- **Carbon Pack:** Bumped `compiler_mir` `2.273.0 -> 2.274.0`.
- **Status:** Advanced `open -> verification_pending` awaiting Phase 2 admitted Stage-2 LLVM binary verification.

## 2. P2 `pr_fast_check_ran_host_lib_of_pr_head_2026-12-31` (`verification_pending -> closed`)
- Confirmed `.github/workflows/pr-fast-check.yml` is removed on `release/1.0.0` (PR `#22715`, matching `main` PR `#22714`).
- Ran `sh scripts/check/check-pr-fast.shs --selftest`: **PASS — 35 selftest fixture(s) checked, 0 wrong** (including `V3b the head's host.shs is not run` and `V3c nor when the base has none`).
- Added and verified:
  - `test/01_unit/scripts/pr_fast_check_head_host_lib_repro_spec.spl`: **2/2 PASS**.
  - `test/01_unit/scripts/pr_fast_check_head_host_lib_prevention_spec.spl`: **1/1 PASS**.
- **Status:** Closed via `allowed_common_global`.
