# A compiled lookup of an integer in a `[f64]` built from integers finds nothing

- Status: fixed (2026-12-26)
- Severity: P2 (wrong value, no message)
- Found: 2026-12-24, macOS arm64, LLVM. Not platform specific.

```
fn t(source: i64):
    val items: [f64] = [source, 2.5, source]
    print "{items[0]} {items.contains(source)} {items.contains(1.0)} {items.index_of(source)}"
fn main():
    t(1)
```

| | `items[0]` | `contains(source)` | `contains(1.0)` | `index_of(source)` |
|---|---|---|---|---|
| compiled, release `704f607af02` plus #20421 | 1.0 | false | true | -1 |
| interpreter (seed), `contains` and `index_of` only | | true | true | 0 |

A compiler from `afe3fab680b` stored the integer unconverted: `items[0]` printed a value near
0, and `contains(source)` was true. `dad2d5ac93c` ("an integer value entering a declared float
slot is converted there") looks like the change; that was read from history, not bisected. The
stored value is right now, so the lookup needs the same conversion.

`test/04_smoke/native_simple_core_contextual_float_lookup.spl` ends with exit 14 for this
reason, and `check-simple-core-runtime-smoke.shs` stops there. Its `tagged_source` case also
expects `contains(1.0)` to be false for a list built from the integer 1, which the conversion
made obsolete.
