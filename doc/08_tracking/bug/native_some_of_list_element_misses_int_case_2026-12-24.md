# Native: `case Some(1)` misses the 1 when the option holds a `list` element

**Status:** OPEN (P1, silent wrong value)
**Date:** 2026-12-24

```
fn q(d: list) -> text:
    val p = Some(d[0])
    match p:
        case Some(true): "T"
        case Some(1): "1"
        case Some(_): "s"
        case None: "n"
print q([true]) + q([1]) + q([false]) + q(["a"])     # T1ss; native code printed Tsss
```

`d.first()` in the place of `Some(d[0])` gives the same. The same on release b916df4db01. The payload is the tagged word, the integer case compares it with
the plain number; bool cases compare both forms since #20288. Not repaired.
