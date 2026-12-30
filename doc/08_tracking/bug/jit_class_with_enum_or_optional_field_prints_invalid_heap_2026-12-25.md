# Seed JIT: a class with an enum or optional field prints as `<invalid-heap:...>`

**Status:** closed (2026-12-30 on `release/1.0.0`, `CODE_SHA=d31872fabf8ccc31010c856292214f5b02633060`). Found 2026-12-25 on the deployed Rust seed (linux aarch64).

## Repro

```simple
class C:
    n: i64
class D:
    n: i64
    source: C?
enum K:
    A
    B
class H:
    kind: K
    s: text
fn main():
    print "plain {C(n: 1)}"
    val d = D(n: 1, source: None)
    print "optional {d}"
    val h = H(kind: K.A, s: "x")
    print "enum {h}"
```

`simple run` prints `C(n: 1)` for the first and `<invalid-heap:0x...>` for the
other two. The cause was not looked for. The plain class was repaired by
`jit_class_equality_false_and_invalid_heap_print_2026-11-06`.

## Effect

`IoError` has both kinds of field, so every `"{error}"` of an I/O error is
unreadable in this mode. `simple-web-server --single-owner` printed it for an
address that is taken; it prints `error.message` since 2026-12-25.
