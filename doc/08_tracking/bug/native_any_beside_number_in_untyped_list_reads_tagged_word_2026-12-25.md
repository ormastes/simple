# Native: an `any` beside a number in an undeclared list literal reads as another number

**Status:** open
**Severity:** P1
**Found:** 2026-12-25

`val a = [1.5, v]` with a `v: any` that holds 3: `a[1]` prints 0.000...; the interpreter prints 3. The tagged word of `v` is read as an element of the first kind.

```simple
fn j(v: any):
    val a = [1.5, v]
    print "{a[1]}"
j(3)
```

```text
interpreter: 3
native: 0.000...
```

Measured 2026-12-25. A declared `[f64]` with `v` is refused by the type checker (E1003). Expected: a `list`, or the refusal of decision 37.
