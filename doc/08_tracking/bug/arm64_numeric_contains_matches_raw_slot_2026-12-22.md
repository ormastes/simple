# ARM64 numeric `contains` can match the wrong value

**Status:** open. Found 2026-12-22 by review; not reproduced in a guest.

**Owner:** SimpleOS ARM64 runtime.

`rt_numeric_contains_u64` in
`src/os/kernel/arch/arm64/runtime_value_shims.spl` accepts an item when
`item == value` or when the untagged item equals `value`. Array slots are always
tagged (`value << 3`), so the first test is wrong: an array holding 3 also
reports that it contains 24. Values stored as heap wide integers are never
matched.

Fix: compare only the decoded value, and decode wide integers.
