# Bug: seed JIT core-dumps on a trait method defined only in the class body (2026-12-01)

Status: OPEN. Found while trying the typed version of
`os.compositor.glass_dispatch` (see
`desktop_shell_jit_lowering_blockers_2026-12-01.md`).

## Repro

```
trait Back:
    fn get_px() -> i64

class A:
    v: i64
    fn get_px() -> i64:
        self.v

impl Back for A:
    pass

fn read(b: Back) -> i64:
    b.get_px()

fn main() -> i64:
    val a = A(v: 42)
    print "px={read(a)}"
    0
```

Seed `db800f2d82523104`:

| lane | result |
|---|---|
| `SIMPLE_EXECUTION_MODE=interpret` | `error: semantic: type `A` does not implement required method `get_px` from trait `Back`` |
| `SIMPLE_EXECUTION_MODE=jit` | SIGSEGV (rc 139, core dump), also with `SIMPLE_JIT_STRICT=1` |
| JIT, `get_px` moved into `impl Back for A:` | `px=42` |

## Expected

The JIT reports the same missing-trait-method error as the interpreter, or
fails closed into it. It must not crash.

## Notes

The vtable for `A as Back` presumably gets an empty or garbage slot for
`get_px`, because only methods in the `impl` block are collected. Not yet
traced in the seed source.
