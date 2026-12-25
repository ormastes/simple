# Native: `g += 1` on a module `var g: i64? = 5` does not build

**Status:** open
**Severity:** P2
**Found:** 2026-12-25

clang stops with an error on the generated IR; the interpreter gives 6.

```simple
var g: i64? = 5
fn main():
    g += 1
    print "{g ?? -1}"
```

```text
interpreter: 6
native: 1 error generated.
```

Measured 2026-12-25 on 36dbf25f7f3, on 7d716533f47 and on their merge. A local, a field and an element of type `T?` work.
