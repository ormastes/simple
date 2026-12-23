# Lane O1, second branch: integer width rows, 23 December 2026

Host: thor, Linux aarch64. No Stage 2 holds these fixes, so no row is closed.

- "IR route": the compiler source of this branch, run by the Rust seed, writes LLVM IR; clang 23 links it with the real C runtime archive.
- S2B: the Stage 2 built from `92c632e24ed` (not an admitted compiler), `compile --format=native --backend=cranelift` with `SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap`.

## Fixed in source, waiting for a new Stage 2

| bug | spec, seed interpreter | before | after |
|---|---|---|---|
| `selfhosted_signed_narrow_int_no_wrap_2026-12-22`, `selfhosted_u64_shift_right_sign_fills_2026-12-22` (operand from a tuple, a branch or `??`) | `untyped_operand_width_spec.spl` | 0 of 6 | 6 of 6 |
| `phase2_crc32_i64_width_spill_2026_10_27` (`u8 << 4` returned as `u8`) | `cranelift_shift_width_spec.spl` | 9 of 10 (4080) | 10 of 10 (240) |

## Fixed by other lanes, cause confirmed here

- `native_generic_integer_equality_false_2026-12-23`: `fd65cd80c30`. IR route right with it, wrong with only that commit backed out. The text half of the row (`sorted_map_get.spl`) was not run on current source.
- `native_generic_body_operator_on_tagged_words_2026-12-23`, the open item for wide values: right on the IR route (`2163bfca152`).

## Still open

- `placeholder_lambda_as_fn_param_callback_unevaluated_2026-07-20`: a fix that went by the name of the callee broke a user function with a callback parameter. It was removed after review; the row holds the counter-example.

## New, not fixed

- `native_coalesce_chain_reads_payload_three_as_nil_2026-12-23`
- `native_optional_int_array_bare_element_misread_2026-12-23` (also wrong on current source)

## S2B, before these fixes

| program | output |
|---|---|
| `bugclose_o1/coalesce_payload_three.spl` | chain=9 other=4 none=9 |
| `bugclose_o1/optional_int_array_bare_element.spl` | narrow=5,1576781908 wide=40,7 |
| `bugclose_c2/generic_integer_equality.spl` | same=true (last lines: opt=five same=true opt=9) |
| `bugclose_c2/sorted_map_get.spl` | 1, then a pointer in place of five |

## To check on the next Stage 2 (`$S`)

```sh
export SIMPLE_LIB=src SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap
for f in bugclose_c1/narrow_untyped_operand bugclose_c1/u64_shift_untyped_operand bugclose_c2/generic_integer_equality bugclose_c2/sorted_map_get rel100_c21f_b/narrow_width_ops; do
  $S compile test/fixtures/repro/$f.spl --format=native --backend=cranelift -o /tmp/p && /tmp/p
done
```

Each fixture states its expected line. Run them with `$S run` and `native-build --backend llvm` too.

## Specs that fail with and without this branch

Same counts on the original source: `optional_scalar_handle_representation` 3 of 5, `optional_scalar_static_some` 15 of 19, `optional_float_nil_compare_lowering` 1 of 2, `sibling_callable_placeholder` 4 of 9, `placeholder_presence_scan_fusion_contract` 2 of 3. `cranelift_int_pow_negative_exponent` is 2 of 4 here because this seed has no `rt_trap_negative_exponent`; it was not finished on the original source.

## Checked again on release `625ebd6913d` (after #19888)

- Still wrong there: `untyped_operand_width_spec.spl` 0 of 6, `cranelift_shift_width_spec.spl` 9 of 10. This branch merged with that tip: 6 of 6 and 10 of 10.
- The cast in the `??` merge slot stays out. 15 review programs give the same numbers on the IR route as with the cast (one line prints an address and differs on every run, on the base too). Cranelift was not run for `??`; a word copy there keeps an out-of-range literal default (`o ?? 300` for a `u8?`) at 64 bits, as before.
