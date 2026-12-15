# Seed JIT drops whole-receiver reassignment in a `me` receiver

- **Severity:** P3
- **Found:** 2026-12-15, review of `work/seed-toplevel-me-20261215`
- **Component:** Rust seed JIT (HIR/MIR lowering of `me` receivers and `mut` parameters)
- **Status:** open

## Ruling (2026-12-15)

Rebinding a `me` receiver (`w = T(..)`) propagates to the caller. That is correct `me`
semantics and matches the release seed interpreter for a `mut` parameter (66) and for
`self = ...` in a `me` method (55). The branch seed interpreter now does the same for a
free `me` receiver (77).

## Defect

The seed JIT drops the reassignment in all three shapes:

```simple
struct PBox:
    n: i64
    items: [i64]

me free_reassign(w: PBox):
    w = PBox(n: 77, items: [1])          # JIT: caller keeps n=0, expected 77

fn mut_reassign(mut w: PBox):
    w = PBox(n: 66, items: [1])          # JIT: caller keeps n=0, expected 66

impl PBox:
    me reset():
        self = PBox(n: 55, items: [1])   # JIT: caller keeps n=0, expected 55
```
