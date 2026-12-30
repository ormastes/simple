# Native: an optional unit as an operand is refused, the interpreter opens it

**Status:** open
**Severity:** P2
**Found:** 2026-12-25

`a + b` and `a += b` with an `a: Dist?` stop the build ("operator overload for struct Dist"); the interpreter gives the sum. Decision 34 opens a `T?` operand.

```simple
unit Dist: i64 as dd
fn main():
    val a: Dist? = Dist(6)
    print "{(a + Dist(1)).value}"
```

```text
interpreter: 7
native: unresolved method call: operator overload for struct Dist
```

Measured 2026-12-25 on 7d716533f47 and on the merge with 36dbf25f7f3. unit_operand_symbol_v1 answers "no unit" for a declared option.
