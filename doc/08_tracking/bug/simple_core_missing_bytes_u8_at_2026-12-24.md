# simple-core programs that index a `[u8]` do not link

- Status: open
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
