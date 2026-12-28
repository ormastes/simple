# `not_to_contain` counts as no matcher under the JIT spec entry (2026-12-28)

**Status:** open.

With `SIMPLE_JIT_SPEC_ENTRY=1`, a passing `expect(x).not_to_contain(y)` fails
its example with "vacuous expect: expect(...) was never consumed by a matcher".
`to_not_contain` works, and both names are declared in
`src/lib/nogc_sync_mut/spec.spl`. Seen in `docx_image_restore_jit_spec.spl` of
simple-ide, which now uses `to_not_contain`.
