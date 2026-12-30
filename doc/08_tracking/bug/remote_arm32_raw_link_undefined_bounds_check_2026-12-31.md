# Remote ARM32 compile: `__simple_intrinsic_bounds_check` is undefined at link

```simple
use compiler.backend.native.remote_arm32_compile.{compile_remote_arm32_binary}

fn main():
    val r = compile_remote_arm32_binary("fn main() -> i64:\n    0\n", 0x20000000)
    if r.is_err():
        print "err: {r.unwrap_err()}"
    else:
        print "ok: {r.unwrap().len()} bytes"
```

Prints `err: ELF32 raw link: undefined symbol '__simple_intrinsic_bounds_check'`.
On the seed, `layout_key_bare_name` must first be made `pub` (see the shard).
