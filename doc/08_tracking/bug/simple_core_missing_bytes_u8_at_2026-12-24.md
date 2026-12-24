# simple-core programs that index a `[u8]` do not link

- Status: CLOSED (fixed) 2026-12-24
- Severity: P2
- Found: 2026-12-24, macOS arm64, LLVM. Not platform specific.

`check-simple-core-runtime-smoke.shs` stops at `hosted_simple_core_packed_f64`:

```
Undefined symbols for architecture arm64:
  "_rt_bytes_u8_at", referenced from: ___simple_main
```

`39579a3b89a` (2026-12-24, counted `[u8]` reads outside the array) looks like the source of
the call; that was read from history, not bisected. Only the C runtime defines the function
(`runtime_native.c`). `src/runtime/simple_core` needs a twin with the same result and count
for an index outside the array.

The steps of the script after this one, among them `hosted_simple_core_struct_defaults`,
have not run on macOS.

## Fix (2026-12-24)

`src/runtime/simple_core/core_array.spl` now defines `rt_bytes_u8_at`, and also
`rt_bytes_u8_set` and `rt_typed_bytes_u8_unchecked`, which were missing too. They give the
values of the C functions; the unchecked read keeps the bounds check.

Checked on macOS arm64 with `check-simple-core-runtime-smoke.shs`: the new step
`hosted_simple_core_u8_index` and `packed_f64` pass. The script then stops at
`contextual_float_lookup`, see `float_list_from_integers_lookup_misses_2026-12-24`.
Not run on another platform.
