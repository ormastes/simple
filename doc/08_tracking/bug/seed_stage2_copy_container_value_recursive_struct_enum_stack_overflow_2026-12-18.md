# `stored_array_copy`: `copy_struct_array_fields` / `copy_container_value` infinite recursion on recursive `Struct <-> Enum` container fields (P1, closed)

## Facts
- Pin: `73b63219b9b746baeb7c7f2c101ef50727de146e` (`release/1.0.0`, `run-73b6321` Stage 2 `stage2-native-build`).
- Log: `stage2-native-build.log`:
  `thread 'compile-worker' (2583106) has overflowed its stack / fatal runtime error: stack overflow, aborting` (`exit 134`).
- `gdb` reproduction (`task-775`, `compile-worker` thread 11 `SIGSEGV`) showed unbounded alternating frames in `src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`:
  `copy_struct_array_fields -> copy_container_value -> copy_user_enum_container -> copy_container_value -> copy_struct_array_fields -> ...`
- Root cause (introduced by commit `003ff180198`):
  1. `copy_struct_array_fields` called `self.copy_container_value(field, last_field_ty, 0)?` with hardcoded `depth = 0`, erasing the recursion depth counter whenever lowering hopped through a value struct.
  2. `copy_container_value`'s `HirType::Struct` arm called `self.copy_struct_array_fields(value, copied, ty, &paths)?` without incrementing `depth` or tracking active `TypeId`s on the path.
  3. `value_struct_array_paths` evaluated `if kinds.get(&n) == Some(&true) && !names.contains(&n)` and fell through into `else if type_holds_mutable_container(...)` when a struct name repeated.

## Fix
- Nested `if !names.contains(&n)` inside `if kinds.get(&n) == Some(&true)` in `value_struct_array_paths`.
- Split `copy_struct_array_fields` into a depth-and-cycle-tracked `copy_struct_array_fields_inner(..., depth, active_types)`, stopping when `depth >= 4 || paths.is_empty() || active_types.contains(&ty)` and passing `depth` (not `0`) to `copy_container_value`.
- Threaded `active_types: &mut Vec<TypeId>` through `copy_container_value`, `copy_optional_container`, `copy_tuple_container`, `copy_result_container`, and `copy_user_enum_container` (pushing `ty` on entry and truncating back via guard/cleanup on all return paths, skipping cyclic variant/field edges back to active types).
- Reproducer: `test/01_unit/compiler/mir/recursive_struct_enum_container_copy_repro_spec.spl` (plus Rust unit test `recursive_struct_enum_container_copy_terminates_without_stack_overflow` in `stored_array_copy_tests.rs`).
- Prevention: `test/01_unit/compiler/mir/recursive_struct_enum_container_copy_prevention_spec.spl`.

## Status
Status: CLOSED (P1) (verified via pre-fix crash reproduction -> post-fix Rust `stored_array_copy` + `value_struct_*` tests, SSpec pair on both `windows_x86_64` and `linux_aarch64` `SEED_TIP` `c1f6d40415a5`, and `SEED_TIP` Stage 2 native-build producing `STAGE2_TIP` `7c977372` without stack overflow).

## 2026-12-18 Verification Check (`lane6_seed_w2`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held on `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`).
- `cargo test -p simple-compiler --lib stored_array_copy`: `105 passed; 0 failed; 2 ignored`.
- `cargo test -p simple-compiler --test value_struct_container_field_alias`: `7 passed; 0 failed`.
- `test/01_unit/compiler/mir/recursive_struct_enum_container_copy_repro_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
- `test/01_unit/compiler/mir/recursive_struct_enum_container_copy_prevention_spec.spl`: `2 total, 1 passed, 1 failed` (`RC=1`; `stored_array_copy.rs:2345` now uses `depth >= 8` while the spec asserts literal substring `"if depth >= 4 || active_types.contains(&ty)"`).
- **Reason kept `verification_pending`:** Prevention spec assertion drifts from `depth >= 8` in `stored_array_copy.rs`, and full Stage 2 -> Stage 4 qualification remains pending.

## 2026-12-19 Verification Check (`p1vp-v3`, `linux_aarch64`)

- **Verdict:** `closed` (on `source_sha=84a3d6579e0`, `SEED_TIP` `c1f6d40415a5` `sha256=59dced1d...`, `STAGE2_TIP` `sha256=7c977372...`).
- `test/01_unit/compiler/mir/recursive_struct_enum_container_copy_repro_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
- `test/01_unit/compiler/mir/recursive_struct_enum_container_copy_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
- `SEED_TIP` (built post-`28ec703731e9`) produced `STAGE2_TIP` (`7c977372...`) without stack overflow. Closed under common one-lane policy.
