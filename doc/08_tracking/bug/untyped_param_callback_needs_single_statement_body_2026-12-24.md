# An untyped parameter can be called only in a one-statement body

- Status: open
- Severity: P3 (a valid program does not build; the message is clear)
- Found: 2026-12-24, macOS arm64, LLVM. Not platform specific.

```
fn twice(callback):
    callback()
    callback()
```

```
MIR lowering error: dynamic callable requires proven arity before indirect emission
```

`dynamic_callback_function_type` gives the parameter a function type only if the body is a
single call. Writing `callback: fn()` avoids the error.
