# A struct that holds itself through a trait object is copied whole

Status: open, P2. Native LLVM. The printed value (299) is right; the cost is not.

```simple
trait Tr:
    fn val() -> i64
struct A:
    v: i64
    p: i64
    q: i64
    b: Tr?
struct B:
    v: i64
    p: i64
    q: i64
    a: A?
impl Tr for B:
    fn val() -> i64: self.v
fn main() -> i64:
    var a = A(v: 0, p: 0, q: 0, b: None)
    for i in 0..300:
        val b = B(v: i, p: 0, q: 0, a: Some(a))
        a = A(v: i, p: 0, q: 0, b: Some(b))
    print a.v
    0
```

`A` holds a `Tr` object, `B` implements `Tr` and holds an `A`. Every store copies
the whole chain built so far: about 452,000 allocations for 300 links, which fits
growth with the square of the length (only this length was measured).

| Build (linux_aarch64, 2026-12-31) | Allocations | Time |
|---|---|---|
| release/1.0.0 of that day | 451,923 | 0.10 s |
| the same, `SIMPLE_NATIVE_TEXT_RC=3` | 451,931 | 0.13 s |
| PR #22534 at 0f0ccc91aee | 451,920 | 0.12 s |
| the same, `SIMPLE_NATIVE_TEXT_RC=3` | 451,943 | 0.41 s |

The copier in `value_copy_resources_v1.spl` stops at a struct that it is already
copying when the path goes through an option, a list or a dict. The path through
a trait object does not stop.

PR #22534 adds `_struct_clone_reaches_chain_v1`, which keeps a struct that can
hold itself from getting a clone helper. It does not follow a trait to the
structs that implement it, so `A` and `B` get helpers; with RC=3 the program
takes about three times as long.

A repair needs a stop for the trait path in the copier, and the same path in
`_struct_clone_reaches_chain_v1`.
