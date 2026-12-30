# Untyped gzip byte reader dispatch

**Status:** CLOSED (2026-12-23). A program built by rc.78 converts the byte and parses the text.

Commit b402f7d6e99 typed the gzip reader argument and extracted an explicit
`[u8]` match binding. This preserves production behavior but bypasses the
original untyped reader compiler defect.

The first faulty boundary is erased method dispatch after a tagged index
read. `lower_any_runtime_index_get` already uses the byte-aware `rt_index_get`
and marks its result as a runtime value. The erased text-builtin admission in
`method_calls_literals.spl` nevertheless routes `.to_i64()` to text parsing.
Returning the tagged word unchanged through `rt_to_int_dynamic` also gives
an incorrect integer. The candidate routes positively marked runtime values
with no competing collection/nominal/scalar owner to the existing
`rt_any_to_int` conversion. That runtime owner parses text and unboxes numeric
values. Raw scalar conversion retains its existing route. No C/runtime logic
was added and no gzip API annotation was removed.

The shared native fixture and qualification limitations are documented in
`gzip_optional_collection_payload_provenance_2026_10_21.md`. Exact byte values
139 and 255, a nil reader, erased text parsing, and raw integer conversion are
asserted. All behavioral checks remain UNRUN until an admitted producer exists.

## 2026-12-23: checked in native code

`test/02_integration/compiler/backend/erased_byte_reader_native_spec.spl` builds a small program with rc.78
(pure-Simple Stage 2, linux aarch64, LLVM). Through a `data` parameter without a type, `data[i].to_i64()` gives 139
and 255 for bytes, -1 for nil, 139 for the text "139" and 139 for the integer. The shared probe named above stopped
on an optional collection check before it came to the reader, so this fixture contains only the reader.
