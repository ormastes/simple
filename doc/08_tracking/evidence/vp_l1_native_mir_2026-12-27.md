# VP-L1 Common Essential Verification-Pending Bug Closure Evidence (Native MIR Batch)

- **Date:** 2026-12-27
- **Lane:** `vp-l1-native-mir` (`work/rel100-vp-l1-native-mir-20261227`)
- **Base Commit SHA:** `1224139c659904c737009910f86a85f791d1b580`
- **Environment:** `linux_aarch64` (`CLANG=/usr/lib/llvm-18/bin/clang`, `SIMPLE_FILE_WORKERS=1`)
- **Admitted Stage-2 Compiler:** `/home/yoon/.cache/rel100-boot/out/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
  - `sha256`: `058249da04f49b2f6206e256aa301aa6cf440cb0d9f674a5cc67857a14352779`
  - `source_sha`: `b4765dcc2d56fc09a4574cf05ff552e1090870c7`
- **SSpec Host Runner:** `/home/yoon/dev/simple/bin/local/simple`
  - `sha256`: `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

---

## Compiler & Spec Residual Repairs Landed in VP-L1

1. **`src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl` (`rsf_inline_lambda_param_is_readonly_v1` / `rsf_inline_lambda_operand_ok_v1`)**:
   - Destructured `(lets, builtin_for_vars) = struct_param_let_inits_v1(body_blk)`, threaded `builtin_for_vars` into `struct_param_builtin_operand_v1(expr, lets, builtin_for_vars, self.symbols, 0)`, and guarded `HirExprKind.For` against `builtin_for_vars`, resolving the 4-arg vs 5-arg signature mismatch left behind by `f31da5912560` when compiling inline lambdas over unit/struct parameters (`unit_values/every_place.spl`).
2. **`src/compiler/70.backend/backend/interpreter_optional.spl` (`eval_unit_binop_v1`) & `src/compiler/70.backend/backend/interpreter_binop.spl`**:
   - Handled `HirBinOp.Eq` and `HirBinOp.NotEq` in `eval_unit_binop_v1` (and before `eval_binop_dunder` on `Value.Option`) so comparing a `unit`/`newtype` against a different `unit`/`newtype` or scalar evaluates directly to `false` / `true` per Decision 48 instead of dispatching into auto-derived `newtype::__eq__` with a non-struct right-hand operand (`Mark(5) == 5`, `Some(Mark(5)) == Some(5)`).
3. **`test/01_unit/compiler/mir/optional_list_text_native_spec.spl`**:
   - Escaped literal braces `\{k: 1\}` inside `WANT` so the spec executes cleanly on the bootstrap test runner (`1/1 PASS`).

---

## Per-Shard Verification Matrix (10/10 Closed)

| # | Bug ID | Admitted Stage-2 `native-build --backend llvm` Artifact Digest(s) & Verdict | Reproducer Spec (`PASS`) | Prevention Spec (`PASS`) |
|---|---|---|---|---|
| 1 | `native_array_last_index_of_has_unresolved_hosted_2026-12-25` | `arr_last.exe` (`b562f367c58fcc792587e90ee70e433966099f4476ec758110ecded504f1a1e4`, `array-last-index-of PASS`), `arr_mem.exe` (`cbfb9f66f5dcbaa3c970809e7cb4a81a7202edbac925d74e98ed3da94eae0b5f`, `array-membership PASS`), `arr_flt.exe` (`85dea8729bb9b11ec76edcd180edfad8e29e8aa848452220d1f03be64fa16003`), `arr_oth.exe` (`5af2862cdb16efe3688ca81c6e521cb5cb20ffc7968b7b573c418c47c825b92b`) — 4/4 `BUILD=0 RUN=0` | `test/01_unit/compiler/mir/array_lookup_hosted_native_spec.spl` (5/5) | `test/01_unit/compiler/mir/array_lookup_hosted_native_prevention_spec.spl` (2/2) |
| 2 | `native_concat_of_text_from_optional_list_read_is_address_2026-12-24` | `dict_opt.exe` (`3be8d2d7d197b79309b99ed9bb4716c8dbeaec57d08898d58fd95e682afa9c9a`), `dict_kinds.exe` (`8d96a379207ea9b8b6e55d2390e21d8bde286380c46ea9d1e5c72131dc9efa15`), `opt_list_concat.exe` (`e76024d1193d1f35756cd7bf402f8a5d00b7f625a820f4ac15a2b4f7a945ee4e`, `get s:b / last s:b / ifval s:b / dict s:b`) — 3/3 `BUILD=0 RUN=0` | `test/01_unit/compiler/mir/dict_get_optional_value_native_spec.spl` (2/2) | `test/01_unit/compiler/mir/optional_text_read_concat_native_prevention_spec.spl` (1/1) |
| 3 | `native_negative_index_stops_2026-12-24` | `neg_idx_ok.exe` (`83b8a7350149c475cb435f22bf899f6ae5f300d752920dc90501dd5fbf3987bf`, `30 11 4.5 bb 9 18446744073709551615 7 c`, `RUN=0`), `neg_idx_oob.exe` (`8f5415296227d54d95089de135efa470e0aaa9f604b0a22a5df8a364821723d8`, `RUN=1` `array index out of bounds: index is -4 but length is 3`); kernel runtimes also aligned via `#20956` (`ddced3e923d4`) | `test/01_unit/compiler/mir/negative_index_native_spec.spl` (5/5) | `test/01_unit/lib/engine/physics/physics2/node_without_body_spec.spl` (3/3) |
| 4 | `native_two_different_units_compare_equal_2026-12-24` | `unit_cmp.exe` (`6c0e295b72ae123824b1b2d9c0937e6ccfa6ab56bc9fa1a11b4bb9d835160674`, `false true false true false false true` + `[W-UNIT-EQ-MIXED]` advisories emitted) | `test/01_unit/compiler/mir/unit_values_native_spec.spl` (14/14) | `test/01_unit/compiler/mir/unit_mixed_equality_native_prevention_spec.spl` (4/4) |
| 5 | `native_u64_list_map_after_slice_or_filter_zero_2026-12-24` | `u64_mapped.exe` (`b06e71a6f3fd54cca3536b144b86e8c3d9d661f4d7742d386e0d510a4227fb63`, all 14 output lines of `packed_u64_array_ops/mapped.spl` exact, `BUILD=0 RUN=0`) | `test/01_unit/compiler/mir/packed_u64_array_ops_native_spec.spl` (7/7) | `test/01_unit/compiler/mir/packed_u64_slice_filter_map_prevention_spec.spl` (1/1) |
| 6 | `native_unit_compared_with_number_ends_program_2026-12-24` | `unit_cmp.exe` (`6c0e295b72ae123824b1b2d9c0937e6ccfa6ab56bc9fa1a11b4bb9d835160674`, `BUILD=0 RUN=0`, `W-UNIT-EQ-MIXED` advisories) and `unit_ord_bad` (`Dist(5) < 6` refused at MIR compile time with `a unit has no '__lt__' with this operand; use '.value'`, `BUILD=1`) | `test/01_unit/compiler/mir/unit_values_native_spec.spl` (14/14) | `test/01_unit/compiler/mir/unit_mixed_equality_native_prevention_spec.spl` (4/4) |
| 7 | `nil_as_int_does_not_stop_in_compiled_lanes_2026-12-25` | `nil_i64.exe` (`97478d59fedd0b47b74a5271816b68c239574b606f0cda05982fbae9fbc41d8b`, `RUN=1` `cannot cast nil to i64`), `nil_u8.exe` (`f75877a8b008a00a9439349e75b3f78a4872a5ffda023687e76f1b30aa20c90f`, `RUN=1` `cannot cast nil to u8`) | `test/01_unit/compiler/mir/nil_as_int_native_repro_spec.spl` (2/2) | `test/01_unit/compiler/50.mir/nil_as_int_prevention_spec.spl` (4/4) |
| 8 | `native_captured_record_field_reads_first_field_2026-12-24` | `cap_rec.exe` (`671b99136d4f522399ea6b92c62d6f596429713d656901f78ca988e2f85b1647`, `9`), `cap_rec_text.exe` (`88d90c5bd85f3357b30e6025814573540616c3d97b2fe024a036f65c85fae42f`, `9 \| bb 2 \| 7 9 \| a-bb`); backend-independent MIR `GetField` index `1` verified under both `llvm` and `cranelift` target contexts | `test/01_unit/compiler/mir/captured_record_field_native_repro_spec.spl` (2/2) | `test/01_unit/compiler/mir/captured_record_field_native_prevention_spec.spl` (1/1) |
| 9 | `native_list_any_if_val_binder_eighth_2026-12-24` | `list_any_iv.exe` (`35e632eb8b50f2b66c969728b3c1bad91384bee2c7b3e1480a8b1f03197b651b`, `4 4 / 9 9 / 10 10 / 1001 1001`, `BUILD=0 RUN=0`) | `test/01_unit/compiler/mir/list_any_if_val_binder_eighth_repro_spec.spl` (2/2) | `test/01_unit/compiler/mir/list_any_if_val_binder_eighth_prevention_spec.spl` (1/1) |
| 10 | `native_optional_list_print_eightfold_2026-12-24` | `opt_list_8x.exe` (`d93df902e54e98e9a4a14f348c7da6f38f1de2eb2c07c3091eef15f0927d036d`, `[3, Option::None, 5]`), `opt_full.exe` (`c85939a49c765bcd723298b6758e9fe4b183e2f48be9dfef339769fabbbeb8bf`, all 31 lines of `list_element_text/optional.spl` exact) | `test/01_unit/compiler/mir/optional_list_print_eightfold_repro_spec.spl` (2/2) | `test/01_unit/compiler/mir/optional_list_text_native_spec.spl` (1/1) |
