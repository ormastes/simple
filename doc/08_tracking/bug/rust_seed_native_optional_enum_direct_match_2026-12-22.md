# Rust seed native code: an optional enum matched directly takes the wrong arm

- **Status:** OPEN
- **Date:** 2026-12-22
- **Area:** Rust seed, native code generation, freestanding x86_64 target

`opt` is a `Mark?` made with `Some(Mark.Press)`:

| form | result |
|---|---|
| `match opt: Mark.Hover: ...` and `Mark.Press: ...` | takes the first arm |
| `match opt: case Mark.Press: ...` and `case _: ...` | takes `_` |
| `opt == Mark.Press`, `opt == Some(Mark.Press)` | false |
| `if val Line(n) = opt` with a payload enum | no match |

Right: `None` in every form, patterns written `Some(Mark.Press)`,
`if val Some(v) = opt` and then matching `v`, `match opt!` after a nil check,
and an optional returned bare (`return Mark.Press`).

In the same probe `a[i] = a[i] + y` with a variable index, `X = X + y` on module
variables and f64 fields were right in all 18 cases.

## Effect on the SimpleOS desktop

None found. A scan of the 824 live modules of the x86_64 desktop kernel listed
six candidates. In all six the matched value is not optional, or the pattern is
`Some(...)`. The scan resolves names, not types, so it can miss a value whose
type is only inferred.
