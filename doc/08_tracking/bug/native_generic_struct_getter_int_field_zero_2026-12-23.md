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

## Exact commands

From the worktree root, with rc.78 `simple-runtime` (sha256 737153014fed) at `/home/yoon/.cache/simple-rc78/x/bin/simple-runtime`:

```sh
S=/home/yoon/.cache/simple-rc78/x/bin/simple-runtime
SIMPLE_LIB=src SIMPLE_BINARY=$S $S compile test/fixtures/repro/rel100_value_gaps/generic_struct_getter.spl --format=native --backend=cranelift -o build/getter_cl
file build/getter_cl     # ELF 64-bit LSB pie executable, ARM aarch64, dynamically linked
build/getter_cl          # get=0 sum=0 / fget=1.5
SIMPLE_LIB=src SIMPLE_BINARY=$S $S run test/fixtures/repro/rel100_value_gaps/generic_struct_getter.spl   # get=5 sum=12 / fget=1.5
```

The handover wrapper `bin/s2.sh` adds only a cache scope and a 6 GB memory scope to these. `--format=native` is needed: without it `compile` writes a file that is not executable (`file` says `data`).
