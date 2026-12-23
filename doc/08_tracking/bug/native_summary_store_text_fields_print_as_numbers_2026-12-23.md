# Native: text fields read from the summary store print as raw numbers

- Status: open
- Severity: P1
- Seen on: macos_aarch64 only so far (LLVM, compiler sha256 `99fe945acd6a3f1e25a2c2bf0f0156a47d983244f8f87dbc43dd9fc72f73eba5`, source `99b482682fd` plus PR #19996)
- Split from: `2026-10-30_summary_store_byte_paging_spec_timeout_after_value_q_fix`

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
