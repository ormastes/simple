# Native: one match with literal cases and enum payload cases is refused

**Status:** FIXED (P3, 2026-12-25, lane-c11)
**Date:** 2026-12-24

```
match d[0]:
    case true: "T"
    case 1: "1"
    case V.P(true): "p"
    case V.Q(1): "q"
    case _: "-"
```

On a `list` element. The interpreter runs it; native code stops the build with "enum match: unsupported arm pattern". The same on release b916df4db01.
