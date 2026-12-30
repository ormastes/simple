# Native: a `list` taken out of an option, a result or an enum payload reads its elements wrongly

**Status:** OPEN (P1, silent wrong value)
**Date:** 2026-12-24

```
val a: list? = [3, 4]
if val e = a: print "{e[0]} {e[1]}"        # 3 4; native prints an empty text and <value:0x4>

fn o() -> Result<list, text>: Ok([1, 2])
match o():
    case Ok(e): print "{e[0]} {e[1]}"      # 1 2; native prints <value:0x1> 0.0

fn t(n: i64) -> Result<list, text>: if n > 0: Ok([1, "x"]) else: Err("bad")
fn q(n: i64) -> Result<text, text>:
    val d = t(n)?
    Ok("{d[0]} {d[1]}")
print "{q(1) ?? "z"} {q(0) ?? "z"}"        # 1 x z; native prints 187881945521249 187881945527585
```

An enum payload `Has(d: list)` prints `<value:0x1>` for the integer 1 as well. Rust seed, LLVM lane, the same on release fb662ed1eb0 and on the branch of
decision 37. The literal is stored right: `val d: list = o() ?? []` reads it back. The binding that comes out of the payload does not know that its elements are
tagged words. Found in review 130.

Likely related, not measured further: `for r in d` over `val d: [list] = [["a", "b"], [1.5, 2.5], [true]]` prints `TLF ` for `r[0]` of the first row; the next rows are right.
