# Native: text fields read from the summary store print as raw numbers

- Status: CLOSED (fixed) 2026-12-24: `summary_store_byte_paging_spec` passes 4/4 natively on macOS arm64 with the admitted Stage 2 `26ae7c85553b` (source `afe3fab680b`, contains `8a360b8fd61`)
- Severity: P1
- Fixed on: `linux_aarch64` (LLVM, awaiting rebuilt Stage 2 `macos_aarch64` verification of `summary_store_byte_paging_spec`)
- Split from: `2026-10-30_summary_store_byte_paging_spec_timeout_after_value_q_fix`

## Root cause & fix (2026-12-23, lane-a34)

Reproduced on `linux_aarch64` via tip LLVM+clang lowering (`native_program_output`): `generic_lookup_text_field.spl` failed 4/9 (`writer`, `both`, `block writer`, `block both` all printed `got=25817019805328` while direct typed text interpolation printed `abc123`).

`option_text_value` in `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:1029` called `rt_interp_cstr`, stripping the tagged `SplString` handle to a raw `char*` (`s->data`). Typed text consumers tolerated the raw pointer, but untyped/generic `RuntimeValue` consumers (`same()`, `std.spec`'s `expect().to_equal()`, `rt_value_to_string`, `rt_native_eq`) read the 8-byte-aligned raw pointer as an integer/mismatch.

Replaced the `rt_interp_cstr` call in `option_text_value` with a copy to `result_type` (`Opaque("str")`), which LLVM lowers to `inttoptr i64 ... to ptr` and preserves the tagged `RuntimeValue` string handle. Verified post-fix: `generic_lookup_text_field` 9/9 PASS, `option_text_unwrap_preserves_handle_native_spec.spl` 1/1 PASS, `annotated_let_from_optional_arm_spec.spl` 2/2 PASS.

Stays `verification_pending` until a rebuilt Stage 2 compiler runs `test/01_unit/compiler/cache/summary_store_byte_paging_spec.spl` 4/4 on `macos_aarch64`.

`test/01_unit/compiler/cache/summary_store_byte_paging_spec.spl` builds natively and 1 of 4 examples passes. Text fields such as `content_digest` print as numbers. The interpreter passes 4 of 4.

## Candidates, neither shown by a run

1. Writer: `row?` and `value.get_text("content_digest")?` in `stat`, `read` and `page` of `summary_store_v1.spl` lose the type of the optional.
2. Reader: `lookup.value?` on the generic `SummaryLookupV1<T>` loses the types of the fields read afterwards.

`test/fixtures/repro/vpclean_l3/generic_lookup_text_field.spl` copies both paths, also inside a block. Compiled with S2C (sha256 `e5941fe64de1041f7e8070d40f3bbbfde77055a9f533905aca379902f0840e6b`,
source `52511d7e419`) on linux_aarch64 with LLVM it passes 9 of 9. So neither small shape fails there. The next step is the same
program on macOS, then the spec itself on Linux.

## Not the cause, by reading

`native_optional_in_plain_slot_stores_address_2026-12-23`: its document lists an optional in a constructor field as right, and the store
unwraps the value with `?` before it reaches the field. PR #20024 changes field assignment, array literals and dict values.
