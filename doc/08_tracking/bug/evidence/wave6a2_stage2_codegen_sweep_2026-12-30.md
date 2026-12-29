# Wave 6A-2: Genuine Managed Stage-2 Native Codegen / MIR Closure Sweep (2026-12-30)

## Verified Stage-2 Artifact and Provenance

- **Host environment**: `linux-x86_64`
- **Stage-2 compiler binary (`S2`)**: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/simple`
- **Stage-2 SHA-256**: `a302cade03a41b4d38de11bb560657b0dcc32c20218b193dad566afdb5c65528`
- **Stage-2 source SHA**: `22f83b6c195eea7b55869a98cc67b3d157056a66`
- **Provenance receipt**: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/stage2-provenance.receipt` (`stage2-provenance: pure-simple`, SHA-256 `087179d9459bee6e4b8270b5bd61c0a996d616903bae6d9c99d65af67c0d4821`)
- **Sanity receipt**: `/home/yoon/dev/bootstrap-stage2-tip/stage2/x86_64-unknown-linux-gnu/stage2-sanity.receipt` (`stage2-sanity: pass`, SHA-256 `e24c4693dcb0f851d99629c8fc354a9d041ea77c6ad5e9feb37d041e0ee28805`)
- **Execution envelope**: all `S2` invocations run sequentially under `systemd-run --user --scope -p MemoryMax=5G env SIMPLE_LIB=src SIMPLE_FILE_WORKERS=1`, and every compiled native binary executed with `MALLOC_PERTURB_=170`.

## Summary Table (13 / 13 PASS and Closed)

| # | Bug ID | Stage-2 Probes Executed | Verdict | Disposition |
|---|---|---|---|---|
| 1 | `native_equality_with_untyped_mixed_literal_2026-12-24` | 1 (`open_mixed_literal.spl`) | PASS | `closed` (`fixed`) |
| 2 | `native_unwrap_of_optional_generic_struct_forgets_type_2026-12-24` | 2 (`unwrap_optional_generic_struct.spl`, bound optional + `o!` probe) | PASS | `closed` (`fixed`) |
| 3 | `selfhosted_unparsable_hole_in_text_kept_without_message_2026-12-26` | 3 (`run`, `check`, `native-build --backend llvm` on `unparsable_hole.spl`) | PASS | `closed` (`fixed`) |
| 4 | `native_method_on_coalesced_optional_unresolved_2026-12-25` | 1 (7-case `i64?`/`f64?`/`u64?`/chained `??` numeric method binary) | PASS | `closed` (`fixed`) |
| 5 | `native_result_unwrap_or_refuses_bool_and_named_payloads_2026-12-24` | 2 (`result_unwrap_or_bool/main.spl`, all-payloads Bool/Char/Opt/Dict/Tuple/Struct/Class/Enum/Alias/Unit binary) | PASS | `closed` (`fixed`) |
| 6 | `native_list_add_needs_core_c_bundle_2026-12-23` | 2 (`add_int/float/text/commuted/pair` + `ops(d)` with `SIMPLE_NATIVE_RUNTIME_BUNDLE` unset) | PASS | `closed` (`fixed`) |
| 7 | `native_untyped_module_var_lambda_refused_2026-12-25` | 9 (5 positive int/text/f64 reassigned & unreassigned + 4 negative `E-HIR-LAMBDA-VARIABLE-001` controls) | PASS | `closed` (`fixed`) |
| 8 | `unit_values_never_print_their_value_2026-12-24` | 5 (`S2 native-build` basic, all-kinds lists, containers/enums, `unit_cast_back`, plus `S2 run` basic) | PASS | `closed` (`fixed`) |
| 9 | `native_u8_argument_with_plain_literal_beside_nil_times_eight_2026-12-24` | 6 (all 6 native programs from `generic_u8_literal_beside_nil_native_spec.spl`) | PASS | `closed` (`fixed`) |
| 10 | `native_result_of_another_record_through_field_list_arg_return_2026-12-25` | 11 (10 negative compile-refusal cases across return/tail/arg/method/if/var/field/list/dict/closure + 1 legal all-cases binary) | PASS | `closed` (`fixed`) |
| 11 | `native_plain_match_arm_on_optional_misses_2026-12-26` | 8 (`FORMS` 14/14, `THREE`, `READS`, `EMPTY` trap, `NOT_OPTIONAL` refusal, `MAP`/`hamt_node.spl`, `VEC`/`rrb_node.spl`) | PASS | `closed` (`fixed`) |
| 12 | `native_method_on_nested_list_element_refused_2026-12-24` | 1 (`NESTED_LIST_PROG`: `xs[0].reverse()`, `ys[1].reverse()`, `[4, 5].pop()`, `fresh().pop()`) | PASS | `closed` (`fixed`) |
| 13 | `native_result_in_interpolation_prints_empty_2026-12-26` | 7 (`report.spl`, `loop.spl`, untyped/any/unit/str/tuple probe under default and `SIMPLE_NATIVE_TEXT_RC=3`, plus `ptr as text` under `RC=3`) | PASS | `closed` (`fixed`) |

## Detailed Probe Receipts

### 1. `native_equality_with_untyped_mixed_literal_2026-12-24`
- Command: `systemd-run --user --scope -p MemoryMax=5G env SIMPLE_LIB=src SIMPLE_FILE_WORKERS=1 "$S2" native-build --backend llvm -o "$OUT" test/fixtures/compiler/trait_object_equality/open_mixed_literal.spl && MALLOC_PERTURB_=170 "$OUT"`
- Result: `BUILD_RC=0`, `RUN_RC=0`
- Stdout:
  ```text
  typed true
  untyped true
  ```

### 2. `native_unwrap_of_optional_generic_struct_forgets_type_2026-12-24`
- Probe 2a (`test/fixtures/repro/vpclean_r2d/unwrap_optional_generic_struct.spl`): `BUILD_RC=0`, `RUN_RC=0`, stdout: `7 7`
- Probe 2b (bound optional `val o = opt()`, `o.unwrap().item.size`, `o!.item.size`): `BUILD_RC=0`, `RUN_RC=0`, stdout: `7 7 7 7`

### 3. `selfhosted_unparsable_hole_in_text_kept_without_message_2026-12-26`
- Fixture: `test/fixtures/repro/slice_search_faults/unparsable_hole.spl`
- `S2 run`: `RC=0`, stdout `{s[1..}\np { color: red; }\n`, stderr emits `test/fixtures/repro/slice_search_faults/unparsable_hole.spl: warning[W-STR-BRACE-001]: line 5, col 13: {s[1..} in string literal is not a valid interpolation expression and is kept as literal text; use {{ for a literal { and }} for a literal }` and keeps `p { color: red; }` quiet.
- `S2 check`: `RC=0`, stdout ends `Semantic check passed with complete syntax and semantic coverage (1 file(s))`, stderr emits exact same `warning[W-STR-BRACE-001]` for `{s[1..}` only.
- `S2 native-build --backend llvm`: `BUILD_RC=0`, stderr emits `warning[W-STR-BRACE-001]` for `{s[1..}` only; binary `RUN_RC=0`, stdout `{s[1..}\np { color: red; }\n`.

### 4. `native_method_on_coalesced_optional_unresolved_2026-12-25`
- Command: `S2 native-build --backend llvm` on 7-case program covering `(q ?? 0).abs()`, `((q ?? 0) + 1).abs()`, `(q ?? 0).min(5)`, `(f ?? -2.5).abs()`, `(u ?? 0u64).max(8)`, and `(q ?? p ?? 0).abs()`.
- Result: `BUILD_RC=0`, `RUN_RC=0`
- Stdout: `3 0 3 5 2.5 8 7`

### 5. `native_result_unwrap_or_refuses_bool_and_named_payloads_2026-12-24`
- Probe 5a (`test/fixtures/repro/result_unwrap_or_bool/main.spl`): `BUILD_RC=0`, `RUN_RC=0`, stdout: `true false`
- Probe 5b (all payloads: Bool, Char, Optional `i64?`/`Pt?` with `Some`/`None`/`nil`/bare value, Dict, Tuple, Struct, Class, Enum payloadless + payload-bearing, TypeAlias, and transparent units Ratio/Big/Flag/Label/Count): `BUILD_RC=0`, `RUN_RC=0`
- Stdout: `true,false|a,x|3,99,7,88,3,77,3|11,0,7,0|9,1,0|4:ok,0:d|30,3|42,5|3,1|9,5|15,3|3.5,1.25|10,20|true,false|hi,def|7,9`

### 6. `native_list_add_needs_core_c_bundle_2026-12-23`
- Environment: `SIMPLE_NATIVE_RUNTIME_BUNDLE` strictly UNSET (never set to `core-c-bootstrap`).
- Probe 6a (`add_int`, `add_float`, `add_text`, `add_commuted`, `add_pair` from `list_add_default_bundle_native_spec.spl`): `BUILD_RC=0`, `RUN_RC=0`, stdout: `42 3.5 hi! 11 42`
- Probe 6b (`ops(d)` with `+`, `-`, `*`, `<`, `d[0] + d[1]`): `BUILD_RC=0`, `RUN_RC=0`, stdout: `11 9 20 true 25`
- Note: Under `SIMPLE_NATIVE_RUNTIME_BUNDLE=simple-core`, MIR lowering also succeeded with zero `core-c-bootstrap` refusal (only link failed because no prebuilt `simple-core` archive path was set).

### 7. `native_untyped_module_var_lambda_refused_2026-12-25`
- All 9 programs from `test/01_unit/compiler/mir/untyped_module_var_lambda_script_spec.spl`:
  - `p7_int` (reassigned int script var `H`): `BUILD_RC=0`, `RUN_RC=0`, stdout `5\n20`
  - `p7_text` (reassigned text script var `UP`): `BUILD_RC=0`, `RUN_RC=0`, stdout `xa\nxb`
  - `p7_f64` (reassigned f64 script var `F`): `BUILD_RC=0`, `RUN_RC=0`, stdout `3.0\n2.0`
  - `p7_unre_text` (unreassigned text module var `UP`): `BUILD_RC=0`, `RUN_RC=0`, stdout `xv`
  - `p7_unre_f64` (unreassigned f64 module var `H`): `BUILD_RC=0`, `RUN_RC=0`, stdout `3.0`
  - `p7_bad_conflict`: `BUILD_RC=1`, HIR error `[E-HIR-LAMBDA-VARIABLE-001]`
  - `p7_bad_arity`: `BUILD_RC=1`, HIR error `[E-HIR-LAMBDA-VARIABLE-001]`
  - `p7_bad_uncalled`: `BUILD_RC=1`, HIR error `[E-HIR-LAMBDA-VARIABLE-001]`
  - `p7_bad_unre_conflict`: `BUILD_RC=1`, HIR error `[E-HIR-LAMBDA-VARIABLE-001]`

### 8. `unit_values_never_print_their_value_2026-12-24`
- Probe 8a (`p8_basic`, `S2 native-build --backend llvm`): `BUILD_RC=0`, `RUN_RC=0`, stdout:
  `5\n[5, 6]\n5|Dist(5)|9223372036854775808|Big(9223372036854775808)|1.5|Ratio(1.5)|true|Flag(true)|hi|Name(hi)|[5, 6]|[Dist(5), Dist(6)]|5|Option::Some(Dist(5))|nil|Option::None|<Point>`
- Probe 8b (`p8_basic`, `S2 run`): `RC=0`, identical stdout.
- Probe 8c (`p8_lists`, all unit/newtype list kinds incl. negative, wide i64, packed u64/u8, i32, f64/f32, bool, text, nested `[[Dist]]`): `BUILD_RC=0`, `RUN_RC=0`, exact match with `unit_newtype_print_render_spec.spl`.
- Probe 8d (`p8_containers`, Optional, Dict, Tuple, Result, multi-slot Enum unit payloads): `BUILD_RC=0`, `RUN_RC=0`, exact match with `unit_newtype_print_render_spec.spl`.
- Probe 8e (`p8_unit_cast_back`, from `unit_cast_back_spec.spl`): `BUILD_RC=0`, `RUN_RC=0`, stdout: `7 6 5 9 4 3 6.0 2.5 2 ab 0 8 6`

### 9. `native_u8_argument_with_plain_literal_beside_nil_times_eight_2026-12-24`
- All 6 native programs from `test/01_unit/compiler/mir/generic_u8_literal_beside_nil_native_spec.spl`:
  - `p9_pick`: `BUILD_RC=0`, `RUN_RC=0`, stdout `3\n9\n3\n3\n3\n3`
  - `p9_narrow` (`u16`, `i32`, `f32`): `BUILD_RC=0`, `RUN_RC=0`, stdout `300\n7\n-1\nf32-ok`
  - `p9_mk` (`mk<T> -> T?`): `BUILD_RC=0`, `RUN_RC=0`, stdout `3\n9\n3\n3\n-2`
  - `p9_arith`: `BUILD_RC=0`, `RUN_RC=0`, stdout `12`
  - `p9_join`: `BUILD_RC=0`, `RUN_RC=0`, stdout `3\n7\n3`
  - `p9_neg`: `BUILD_RC=0`, `RUN_RC=0`, stdout `9\n-1`

### 10. `native_result_of_another_record_through_field_list_arg_return_2026-12-25`
- Negative compile-time refusals (all `BUILD_RC=1`, zero wrong-layout binary built):
  - `p10_ret_err_bad` (explicit return): `error[E1003] [E-RETURN-TYPE] ... Result<_, B> ... Result<i64, A>`
  - `p10_tail_err_bad` (implicit tail return): `error[E1003] [E-RETURN-TYPE] ... Result<_, B> ... Result<i64, A>`
  - `p10_arg_err_bad` (direct call arg): `MIR lowering error: cannot assign Err(B) to a Result argument whose Err type is A`
  - `p10_method_arg_bad` (method call arg): `MIR lowering error: cannot assign Err(B) to a Result argument whose Err type is A`
  - `p10_if_join_bad` (untyped if branch join): `MIR lowering error: cannot assign Err(A) to a Result branch whose Err type is B`
  - `p10_var_reassign_bad` (untyped var reassign): `MIR lowering error: cannot assign Err(B) to a Result variable whose Err type is A`
  - `p10_field_bad` (class field assign): `MIR lowering error: cannot assign Err(B) to a Result field whose Err type is A`
  - `p10_list_elem_bad` (list element assign): `MIR lowering error: cannot assign Err(B) to a Result array element whose Err type is A`
  - `p10_dict_elem_bad` (dict value assign): `MIR lowering error: cannot assign Err(B) to a Result dict value whose Err type is A`
  - `p10_closure_ret_bad` (typed closure return): `MIR lowering error: cannot assign Err(B) to a Result return whose Err type is A`
- Positive control (`p10_legal_all`: matching record `A`, trait `ErrLike`, `any`): `BUILD_RC=0`, `RUN_RC=0`, stdout `err:5\nerr:6\ntrait-err\ntrait-err\ntrait-err\ntrait-err\nany-err\nany-err`

### 11. `native_plain_match_arm_on_optional_misses_2026-12-26`
- All 7 test groups from `test/01_unit/compiler/mir/plain_arm_on_optional_native_spec.spl`:
  - `p11_forms` + `p11_forms_rest` (all 14/14 lines including line 12 `o own full nil | other full nil`): `BUILD_RC=0`, `RUN_RC=0`, exact match.
  - `p11_three`: `BUILD_RC=0`, `RUN_RC=0`, exact match (`p0`/`p1`/`p2`/`only`/`both`).
  - `p11_reads` (`xs.last().?`, `xs.first().?`, `d.get("k").?`): `BUILD_RC=0`, `RUN_RC=0`, exact match.
  - `p11_empty`: `BUILD_RC=0`, `RUN_RC=1`, stdout `green`, stderr `PANIC: force unwrap failed: expected Some or Ok`.
  - `p11_notopt`: `BUILD_RC=1`, refused cleanly in MIR (`B5b Phase 2 not yet implemented: pattern kind Literal(non-IntLit)`), zero `nil` output.
  - `p11_map` (`src/lib/nogc_async_immut/persistent_map/hamt_node.spl` + `MAP_MAIN`): `BUILD_RC=0`, `RUN_RC=0`, stdout:
    `empty 0 0 -\nset 2 41 v1 s new v39 -\nleft 2 2 v5 s -`
  - `p11_vec` (`src/lib/nogc_async_immut/persistent_vec/rrb_node.spl` + `VEC_MAIN`): `BUILD_RC=0`, `RUN_RC=0`, stdout:
    `empty 0 0 -\npush 2 96 e0 e70 true\nset changed e71\nlast 32 e95\npop 64 e63`

### 12. `native_method_on_nested_list_element_refused_2026-12-24`
- Probe (`NESTED_LIST_PROG` from `test/01_unit/compiler/mir/nested_list_element_reverse_native_spec.spl`): `BUILD_RC=0`, `RUN_RC=0`
- Stdout:
  ```text
  xs=2,1|3,4
  ys=0|4,3
  pop=5,5|5,5
  ```

### 13. `native_result_in_interpolation_prints_empty_2026-12-26`
- Tested under BOTH default environment and `SIMPLE_NATIVE_TEXT_RC=3`:
  - `test/fixtures/compiler/result_interp/report.spl` (default and `RC=3`): `BUILD_RC=0`, `RUN_RC=0`, all 13/13 lines exact match with `RESULT_INTERP_EXPECTED`.
  - `test/fixtures/compiler/result_interp/loop.spl` (default and `RC=3`, 1M rounds): `BUILD_RC=0`, `RUN_RC=0`, stdout `30000000`.
  - `p13_untyped` (untyped `val r = Ok(7)`, `val e = Err("bad")`, mixed reassigned, inline `{Ok(7)}` / `{Err(9)}`, `any`-held Result, `Unit` `{u}:{noop()}`, `str(p)` / tuple `(Ok(7), Pt)` / tuple projection, default and `RC=3`): `BUILD_RC=0`, `RUN_RC=0`, stdout:
    ```text
    untyped: Result::Ok(7) | Result::Err(bad) | Result::Ok(7) | Result::Err(bad) | Result::Ok(7) | Result::Err(9)
    any: Result::Ok(<value:0x7>)
    unit: ():()
    str_tup: <Pt> | (Result::Ok(<value:0x7>), <Pt>) | <Pt>
    ```
  - `p13_ptr_as_text_rc3` (`*i64 as text` under `RC=3`): `BUILD_RC=0`, `RUN_RC=0`, stdout `ptr-ok`.
