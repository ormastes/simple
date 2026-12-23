# Native: one match with literal cases and enum payload cases is refused

**Status:** OPEN (P3, refused loudly)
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
