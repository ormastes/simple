# Native: join accepts d.get(k) as an element

**Status:** open (P3)

```simple
var d: Dict<text, text> = {}
d["k"] = "v"
print [d.get("k"), "e"].join(",")
```

Native prints `v,e`; the interpreter stops with "join needs text elements". The bound form (`val w = d.get("k")`) does the same. Decision 39: a `T?` is not a text, so native has to stop. `[d["k"], "e"].join(",")` and `[d.get("k") ?? "none", "e"].join(",")` are right in both lanes.

The other optional elements (`last`, `pop`, a call returning `text?`) stop natively.

## What was run

Measured on 51358deddd0 (release/1.0.0 with the join check 0fc016da2a0), the pure-Simple compiler run from source: its interpreter, and native LLVM on linux aarch64.
