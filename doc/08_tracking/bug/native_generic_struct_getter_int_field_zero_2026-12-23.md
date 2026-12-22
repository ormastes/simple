# A generic struct's getter returns 0 for an i64 field in native code

**Status:** OPEN (P1)
**Date:** 2026-12-23

```simple
struct Box<T>:
    v: T

impl<T> Box<T>:
    fn get() -> T:
        self.v
```

`Box(v: 5).get()` prints 0 in native code. The program is `test/fixtures/repro/rel100_value_gaps/generic_struct_getter.spl`.

| lane | output |
|---|---|
| Rust seed JIT, rc.78 `run` | get=5 sum=12, fget=1.5 |
| rc.78 `compile --backend=cranelift` | get=0 sum=0, fget=1.5 |
| LLVM IR from release source at 41bf79135e1, linked with a C runtime archive | sum is 0 |

## Cause

The constructor stores the raw `i64` in the field. The getter returns the field as it is. The caller decodes the result as a tagged word (`rt_value_as_int_wide`), which shifts 5 to 0. A `f64` field survives because the float decode accepts raw bits.

## Not fixed

Either the getter boxes a `T` field it returns, or the constructor stores the tagged word. Both change every reader of the field, so this needs its own change. Not run: rc.78 `native-build --backend llvm`.
