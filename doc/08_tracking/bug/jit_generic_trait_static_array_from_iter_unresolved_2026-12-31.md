# Seed JIT: `C.from_iter(self)` in a trait default leaves `array_dot_from_iter` unresolved

```simple
trait IterLike:
    type Item
    me next() -> Option<Self.Item>
    fn collect<C: FromIterLike<Self.Item>>(self) -> C:
        return C.from_iter(self)

trait FromIterLike<T>:
    fn from_iter<I: IterLike<Item=T>>(iter: I) -> Self

struct One:
    n: i64

impl IterLike for One:
    type Item = i64
    me next() -> Option<Self.Item>:
        return None

fn main():
    print "ok"
```

`SIMPLE_JIT_STRICT_ALL=1 simple run t.spl` stops:
`SIMPLE_JIT_STRICT: unresolved external symbol 'array_dot_from_iter'`.
`SIMPLE_EXECUTION_MODE=interpreter` prints `ok`.
