# Wave N Lane 3 — `EditorBuffer.redo`, Record Empty-Option Bare Form, and Generic Class `T?` Method Interpolation (2027-01-02)

## Environment & Binaries
- **Base Commit:** `6d8225df8a` (`origin/release/1.0.0`)
- **Branch:** `work/rel100-wN-lane3-editor-redo-and-opt-print`
- **Host:** `linux_x86_64`
- **Rust Seed (unit & `native_program_output` specs):** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple` (SHA-256: `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)
- **Admitted Stage-2 LLVM Binary (`S2_WL`):** `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wL_out/stage2/x86_64-unknown-linux-gnu/simple`
  - `source_sha`: `bc55a4a8031deb44a3deb82c90fa5cf8219ca8ad`
  - `candidate_sha256`: `e22c3cbe25d2aae11e8c1639d913d65d454dcb84371bf51c2cc5d05fa5add227`

---

## Summary of Targets

| # | Bug ID | Sev | Component | Status Transition | Summary |
|---|---|---|---|---|---|
| 1 | `editor_buffer_redo_does_nothing_2026-12-31` | P3 | `core_lib.editor` | `open -> closed` (`allowed_common_global`) | Implemented bounded multi-step `BufferSnapshot` undo/redo stacks in `EditorBuffer` (+ `EditSession`), cleared redo on every mutating edit, verified RED->GREEN + live Stage-2 LLVM native probe (`RC=0`). |
| 2 | `native_record_print_empty_option_field_form_2026-12-31` | P3 | `compiler.mir` | `open -> verification_pending` (`blk_wn_lane3_stage2_rebuild`) | Threaded `debug: bool` through `__record_to_text_*` thunks and added `bare_none` to `render_optional_interp_operand` / `render_option_by_presence` so bare `"{p}"` prints `nil` for empty optional record fields while `"{p:?}"` prints `Option::None` and present fields keep `Option::Some(v)`. |
| 3 | `native_class_method_prints_own_optional_field_as_pair_2026-12-31` | P2 | `compiler.mir` | `open -> verification_pending` (`blk_wn_lane3_stage2_rebuild`) | Returned `true` for `Optional(bare TypeParam)` in `hir_field_uses_boxed_erased_abi_v1` so generic classes like `class St<T>: top: T?, n: i64` store tagged `RuntimeValue` Option handles and interpolate `"{self.top}"` via `inner_kind=7` instead of falling through to tuple-2 `(false, 0)` / `(false, 16777216)`. |

---

## 1. `editor_buffer_redo_does_nothing_2026-12-31` (`open -> closed`)

### Root Cause & Fix
- `EditorBuffer.redo` in `src/lib/editor/buffer/buffer.spl` was an empty stub (`return`), and `EditorBuffer` only held a single scalar undo snapshot (`undo_text`, `undo_cursor_row`, `undo_cursor_col`, `undo_available`) with no redo stack.
- Added `BufferSnapshot(content, cursor_row, cursor_col)` and bounded `undo_stack` / `redo_stack` (`MAX_UNDO_HISTORY = 1024`) plus `redo_available`, `can_undo()`, and `can_redo()` on `EditorBuffer` (`src/lib/editor/buffer/buffer.spl`), synchronizing the existing `undo_text`/`undo_cursor_row`/`undo_cursor_col`/`undo_available` fields for full backward compatibility and propagating the new fields at both explicit constructor sites in `src/lib/editor/core/session.spl`.
- `undo()` pushes the pre-undo `(text, cursor_row, cursor_col)` snapshot onto `redo_stack` before restoring; `redo()` pops `redo_stack`, pushes the pre-redo state back onto `undo_stack`, clears any active selection, and restores text and cursor; every mutating edit (`insert_at_cursor`, `delete_before_cursor`, `delete_at_cursor`, `replace_content`, `replace_selection_ranges`, `push_undo_snapshot`) clears `redo_stack`. `push_undo_snapshot()` deduplicates identical consecutive snapshots so callers that manually call `push_undo_snapshot()` before `insert_at_cursor` never create duplicate undo frames.

### Verification Evidence
- **Before fix (RED):** `test/01_unit/lib/editor/editor_buffer_redo_repro_spec.spl` -> **0/1 PASS, 1 FAIL** (redo left `"ab"` at col 1 instead of `"axb"` at col 2).
- **After fix (GREEN, Rust seed interpreter):**
  - `test/01_unit/lib/editor/editor_buffer_redo_repro_spec.spl`: **1/1 PASS**
  - `test/01_unit/lib/editor/editor_buffer_redo_prevention_spec.spl`: **4/4 PASS** (multi-step undo/redo chain, all mutating edits clear redo stack, empty undo/redo no-ops, UTF-8 multibyte round-trip)
  - `test/01_unit/lib/editor/editor_buffer_character_columns_spec.spl`: **9/9 PASS**
- **Live Stage-2 LLVM Native Proof (`S2_WL`):**
  - Full-tree `S2_WL native-build --backend llvm --source src/lib --entry-closure` HIR-lowered `src/lib/editor/buffer/buffer.spl`, `piece_table.spl`, `types.spl`, `editor_redo_probe.spl`, `file_ops.spl`, `file_external_compat.spl`, and `io_runtime.spl` cleanly with 0 errors (71/85 closure modules compiled to `.o` before hitting `S2_WL`'s pre-existing HIR hang on unrelated `src/lib/nogc_sync_mut/io/process_ops.spl`).
  - Isolating only the unused `file_atomic_write` stub in a temporary probe root under `build/tmp_gate/` (removed before commit) so `$S2_WL native-build --backend llvm --source src/lib --entry-closure --threads 1` compiled and linked the exact unmodified `src/lib/editor/buffer/buffer.spl`, `piece_table.spl`, `types.spl`, and `editor_redo_probe.spl` (5 modules, 5 objects, full C runtime) succeeded in ~13s:
    - Binary SHA-256: `5756d3203679676e80bcc5712c6115515841b1ae05758422e10f6b8a73a456a8`
    - Execution output: `STAGE2_EDITOR_REDO_PROBE_OK`, **`PROBE_RC=0`** (covering insert -> undo -> redo, multi-step multiline undo/redo + cursor row/col, new edit clearing redo stack, and UTF-8 multibyte undo/redo).

---

## 2. `native_record_print_empty_option_field_form_2026-12-31` (`open -> verification_pending`)

### Root Cause & Fix
- `_interp_render_record_field_v1` in `src/compiler/50.mir/_MirLoweringExpr/expr_enum_dict_interp_v1.spl` unconditionally passed `debug = true` to `render_optional_interp_operand(opt_word, true)`, and `_interp_render_record_value_v1` dropped the `debug` flag from `render_enum_payload_slot_text`. As a result, bare `"{Plain(top: nil, n: 1)}"` and `"{Box<i64>(top: nil, n: 1)}"` printed `Option::None` instead of `nil`.
- Threaded `debug: bool = false` through `_interp_render_record_value_v1` -> `_interp_define_depth_thunk_v1` -> `_interp_emit_record_render_body_v1` -> `_interp_render_record_field_v1` (folding `"\ndebug"` into the thunk hash input when `debug == true` so bare and `:?` thunks never collide while preserving `__record_to_text_<Short>_` prefixes).
- Added `bare_none: bool = false` to `render_optional_interp_operand`, `render_boxed_option_text`, and `render_option_by_presence` in `src/compiler/50.mir/_MirLoweringExpr/expr_string_interp_v1.spl` (with `child_debug = (not bare) and (not bare_none)` for nested records/tuples/units). Calling `render_optional_interp_operand(opt_word, true, not debug)` inside record fields prints `nil` for absent fields in bare interpolation, `Option::None` in `:?` debug interpolation, and preserves `Option::Some(v)` for present fields (matching interpreter output and existing `print_option_field.out` / `option_field_u64.out` expectations).
- Updated `test/01_unit/compiler/50.mir/interpolation_struct_tuple_dict_values_native_spec.spl` to verify both bare `nil` and debug `Option::None` (and fixed a pre-existing unescaped `{n: 7}` literal on line 288).

### Verification Evidence (`native_program_output` LLVM AOT)
- `test/01_unit/compiler/mir/native_record_print_empty_option_field_repro_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/native_record_print_empty_option_field_prevention_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/50.mir/interpolation_struct_tuple_dict_values_native_spec.spl`: **4/4 PASS**
- `test/01_unit/compiler/mir/generic_method_result_values_prevention_spec.spl`: **9/9 PASS**
- `test/01_unit/compiler/50.mir/optional_interpolation_render_spec.spl`: **109/109 PASS**
- `test/01_unit/compiler/50.mir/print_record_label_prevention_spec.spl`: **5/5 PASS**
- Held `verification_pending` with blocker `blk_wn_lane3_stage2_rebuild`.

---

## 3. `native_class_method_prints_own_optional_field_as_pair_2026-12-31` (`open -> verification_pending`)

### Root Cause & Fix
- `hir_field_uses_boxed_erased_abi_v1` in `src/compiler/50.mir/_MirLoweringExpr/expr_call_return_v1.spl` recursed through `HirTypeKind.Optional(inner)` without returning `true` when `inner` is a bare `TypeParam`. Consequently, generic classes whose only type-parameter fields are `T?` (such as `class St<T>: top: T?, n: i64`) were classified as `is_class_erased_container_owner_v1 == true`.
- That bypassed `encode_option_handle_for_erased_param_field_v1` on construction/assignment and caused `render_optional_interp_operand` (`expr_string_interp_v1.spl:304`) to skip `TypeParam` inside methods of `St<T>`, falling through to `(bool, i64)` tuple formatting (`(false, 0)` / `(false, 16777216)`).
- Returning `true` for `self.hir_type_is_bare_type_param(inner)` in the `HirTypeKind.Optional(inner)` arm of `hir_field_uses_boxed_erased_abi_v1` aligns `class St<T>` (and `class Box<K, V>`) with `struct Slot<T>` and `class Both<T>`: `T?` fields uniformly store tagged `RuntimeValue` Option handles, decode cleanly on concrete typed reads / method returns, and render via `inner_kind = 7` inside class methods for both bare `"{self.top}"` and debug `"{self.top:?}"` across `text`, `i64`, `f64`, `bool`, and `nil`.

### Verification Evidence (`native_program_output` LLVM AOT)
- `test/01_unit/compiler/mir/native_class_method_optional_field_interp_repro_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/native_class_method_optional_field_interp_prevention_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/generic_method_result_values_prevention_spec.spl`: **9/9 PASS**
- `test/01_unit/compiler/mir/native_generic_interp_text_opt_prevention_spec.spl`: **1/1 PASS**
- Held `verification_pending` with blocker `blk_wn_lane3_stage2_rebuild`.

---

## Carbon Pack Version Bump & Gate Summary
- Bumped `compiler_mir` from `2.325.0` to `2.326.0` in `config/build/carbon_lib_packs.sdn`.
- Resealed all modified `.sdn` files and verified all 8 mandatory gates cleanly before PR creation and merge.
