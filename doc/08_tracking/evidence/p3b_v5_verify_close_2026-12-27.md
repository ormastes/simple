# Batch V5 Verification & Closure Evidence (`2026-12-27`, Linux `x86_64`)

- **Base commit (`release/1.0.0`):** `799125b4f668cff68a82e3aa0e14ce31121bc533`
- **Stage 3b producer (`P3b-v8`):** `build/p3b-seed-045eb622/simple` (`100M`, built in canonical `--compile-mode=file` from `29ab1c1611`, SHA-256 `045eb622ef26c011bf1b1340944675d91cb91d44fd90ea1918ed8e52a2c320dc`)
- **Host:** `linux_x86_64`

## Summary of Verified Closures (6 P1 bugs)

| Bug ID | Sev | Transition | Live `P3b-v8` Native Evidence | Unit Spec Evidence (2+ distinct specs) |
|--------|-----|-----------|-------------------------------|----------------------------------------|
| `native_char_value_is_text_handle_2026-12-23` | P1 | `verification_pending -> closed` | `P3b-v8` `native-build` `char_probe.spl`: `BUILD_RC=0`, output `alpha|omega|alpha|omega`, `RUN_RC=0`. | `test/01_unit/compiler/50.mir/native_char_code_point_repro_spec.spl` (1/1 PASS), `test/01_unit/compiler/50.mir/native_char_code_point_prevention_spec.spl` (3/3 PASS) |
| `native_class_in_tuple_or_array_compared_by_content_2026-12-24` | P1 | `verification_pending -> closed` | `P3b-v8` `native-build` `test/fixtures/compiler/class_identity_eq/probe.spl`: `BUILD_RC=0`, 10/10 lines matched (`list=11`, ..., `gen_eq=10,10,10`), `RUN_RC=0`. | `test/01_unit/compiler/mir/container_equality_native_repro_spec.spl` (1/1 PASS), `test/01_unit/compiler/mir/native_class_identity_eq_prevention_spec.spl` (7/7 PASS) |
| `native_coalesce_some_list_default_reads_empty_2026-12-26` | P1 | `verification_pending -> closed` | `P3b-v8` `native-build` `coal_list.spl`: `BUILD_RC=0`, output `3 2`, `RUN_RC=0`. | `test/01_unit/compiler/mir/coalesce_some_list_default_repro_spec.spl` (1/1 PASS), `test/01_unit/compiler/mir/coalesce_some_list_default_prevention_spec.spl` (1/1 PASS) |
| `http_chunk_size_wraps_to_last_chunk_2026-12-24` | P1 | `verification_pending -> closed` | `P3b-v8` `native-build` `http_chunk.spl` (`hex_chunk_size("800000000")`, `"800000005"`, `"10"`): `BUILD_RC=0`, output `-1 -1 16`, `RUN_RC=0`. | `test/01_unit/lib/nogc_async_mut/http_server/wire_length_overflow_spec.spl` (14/14 PASS), `test/01_unit/lib/nogc_async_mut/http_server/http1_wire_policy_spec.spl` (10/10 PASS) |
| `native_cast_to_bool_of_text_and_float_wrong_2026-12-24` | P1 | `verification_pending -> closed` | `P3b-v8` `native-build` `cast_bool.spl` (`"" as bool`, `"x" as bool`, `0.0 as bool`, `1.5 as bool`): `BUILD_RC=0`, output `false true false true`, `RUN_RC=0`. | `test/01_unit/compiler/95.interp/cast_to_bool_spec.spl` (6/6 PASS), `test/01_unit/compiler/backend/llvm_bitcast_pointer_bool_spec.spl` (14/14 PASS) |
| `native_concat_of_text_from_optional_list_read_is_address_2026-12-24` | P1 | `verification_pending -> closed` | `P3b-v8` `native-build` `opt_concat.spl` (`hello! world?`, `RUN_RC=0`) + `test/fixtures/compiler/dict_get_optional_value/main.spl` (10/10 lines matched, `RUN_RC=0`). | `test/01_unit/compiler/mir/dict_get_optional_value_native_spec.spl` (2/2 PASS), `test/01_unit/compiler/50.mir/dict_get_optional_value_prevention_spec.spl` (1/1 PASS), `test/01_unit/compiler/mir/tagged_text_concat_reassignment_spec.spl` (10/10 PASS) |
