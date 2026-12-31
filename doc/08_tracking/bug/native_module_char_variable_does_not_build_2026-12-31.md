# A module variable declared `char` stops the native build

Status: open 2026-12-31. Seen with the compiler sources of release/1.0.0 run by the
seed on Windows x86_64.

```
var x: char = 'c'

fn main():
    print("a")
```

The variable need not be used. clang refuses the module:

```
error: constant expression type mismatch: got type 'ptr' but expected 'i32'
@g_..._x = hidden global i32 getelementptr inbounds ([2 x i8], ptr @.str.0, i64 0, i64 0), align 2
```

The storage has the type of a character, but its first value is the text `"c"`. The
place in the compiler that should turn the literal into a character is not found yet.
The build stops, so no program runs with a wrong value.

These build and print `c`: `val x: char = 'c'` at module level, `var x = 'c'` at module level
without the type, and `var x: char = 'c'` inside a function.

Workaround: leave the type out.
