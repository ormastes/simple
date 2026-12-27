# Native: `xs.filter(p)` in a generic function gives an empty list for T = i64

Status: verification_pending. Severity: P1, silent wrong value.
Found in review 157 on release/1.0.0, native LLVM, linux aarch64.

```
fn has<T>(xs: [T], p: fn(T) -> bool) -> bool: xs.filter(p).len() > 0
fn main():
    print "{has([1, 2], \x: x > 1)}"
```

Wanted `true`; native prints `false`. With T = text the result is right.
