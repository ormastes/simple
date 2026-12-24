# Native: a `list` element in an array literal beside a text prints an address

**Status:** OPEN (P1, silent wrong value)
**Date:** 2026-12-24

```
fn c(d: list) -> text:
    val a = [d[0], "q"]
    "{a[0]}"
print c(["ab", "cd"])     # ab; native code printed 193166493694721
```

`[d[0], 7]` on integers is right. The same with `val x = d.first()` and `[x, "q"]`. Measured on `work/rel100-absent-native-c21f` with the list elements of
#20289 merged; release itself was not run, the lowering of the literal is the same there. Not repaired.
