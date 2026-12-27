# Rust seed: `xs.join(sep)` formats elements that are not text

Status: fixed. Severity: P3.

`join` is defined for `[text]` only (decision 39). The seed formats every other
element, and its two lanes disagree:

```
val o: [i64?] = [Some(1), None]
print(o.join(","))
```

| lane | result |
|---|---|
| seed interpreter | `Option::Some(1),Option::None` |
| seed JIT | `Option::Some(1),nil` |
| self-hosted interpreter | stops: "join needs text elements" |

Wanted: the same stop. The seed is the bootstrap lane, so this waits until the
count of `W-JOIN-NON-TEXT` shows src/compiler clean. Compiler source must not
rely on the formatting.

See native_join_on_non_text_elements_prints_only_separators_2026-12-24.
