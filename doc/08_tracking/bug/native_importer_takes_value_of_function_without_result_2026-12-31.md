# The importer takes a value from a method that returns nothing

Status: open, found 2026-12-31. Checked with the compiler sources run by the seed, on
release `aabf31f00f8` (what the programs print) and on `dc696c6183a` (the warnings).

```
# m1.spl
pub class Buf:
    n: i64
    me plain(x: i64):
        self.n = x

# main.spl
use m1.{Buf}

fn main():
    var b = Buf(n: 3)
    val k = b.plain(4)
    print("{k}")
```

prints `0`. In the module that declares `Buf` the same `main` prints `()`, and the build warns
W-UNIT-VALUE-USED. The importer gives no message: for a method without `->` it assumes
an i64. With `->` left out by mistake the caller computes with 0: `b.plain(4) + 1` is 1.

| use of the call at the importer | warning in the own module | at the importer |
|---|---|---|
| `val`, typed `val`, argument, `return`, last value, list element, field | yes | none |
| operand, `==`, `if`, text, assignment | none | none |

The second row is a gap of the warning itself.

A method without `->` that does give a value is the worse half, a wrong value: see the
programs in the pull request that repairs the undeclared return types (#22473). The two
should be repaired together: the importer has to know "nothing" and "not known" apart.
