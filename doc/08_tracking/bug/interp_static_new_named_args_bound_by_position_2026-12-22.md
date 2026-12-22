# Interpreter: named arguments of a static new are bound by position
Status: open


Found 2026-12-22. P1 (silent wrong value), open.

```simple
struct P:
    a: i64
    static fn new(a: i64 = 0, b: i64 = 0, c: i64 = 0) -> P:
        P(a: a * 100 + b * 10 + c)
fn main():
    print "{P.new(a: 1, c: 5).a}"
```

The interpreter prints 150: `c: 5` lands in `b`. Strict JIT prints 105, and the
interpreter does too when the function has any name other than `new`.

Cause, by reading: the branch `method == "new" && classes.contains_key(..)` in
`src/compiler_rust/compiler/src/interpreter_method/mod.rs` evaluates the
arguments into a plain list and calls `exec_function_with_values`, which drops
the names. Not fixed in this lane.
