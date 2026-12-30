# Native: the elements of an untyped [None, text] list are addresses

**Status:** open
**Severity:** P1
**Found:** 2026-12-24

`val m = [None, "c"]`: `m[0]` and `m[1]` print large numbers. The interpreter gives nil and c. With the type written, `val m: [text?] = ..`, native is right.

```simple
val m = [None, "c"]
print "{m[0]} {m[1]}"
```

```text
native: 190184104952753 190184104954913
interpreter: nil c
```

The option-operand lane gives a list its option type only where an element is known to be a `T?`; a bare None beside a text is not covered. Expected by decision 37: `[text?]`.
