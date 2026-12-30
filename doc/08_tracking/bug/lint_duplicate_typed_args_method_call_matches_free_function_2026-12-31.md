# Duplicate-typed-args lint takes a method call for a free function

```simple
struct Printer:
    n: i64

impl Printer:
    fn emit(label: text, flag: bool):
        pass

fn emit(x: i64, y: i64):
    pass

fn main():
    val p = Printer(n: 1)
    p.emit("a", true)
```

`simple lint` reports `unnamed_duplicate_typed_args` for the `p.emit` line. The
method's two parameters have different types.
