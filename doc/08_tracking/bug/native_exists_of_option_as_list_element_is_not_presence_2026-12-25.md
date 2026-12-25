# Native: `val bs: [bool] = [a.?, false]` stores the payload, not the presence

**Status:** open
**Severity:** P1
**Found:** 2026-12-25

Row A of the `x.?` review: `bs[0]` is false for Some(0) of i64 and u8, Some(false), Some(true), Some(0.0), Some(1.5) and a record, and true for None of a text, a record and a list. By decision 40 a list element declared bool is a bool place. With `t: text?`, `[t.?, false]` exits with -1.

```simple
fn j(a: i64?) -> bool:
    val bs: [bool] = [a.?, false]
    bs[0]
fn main(): print "{j(Some(0))}"
```

```text
native: false
interpreter: true
```

Measured 2026-12-25 in review-exists-bool-result.md (0a26fa6a5e4, 7ac6a6a2ee6) and, for Some(0) of i64, on cc59b10c83a; the interpreter gives true there. TOGETHER WITH THE REPAIR: `simple check` refuses the untyped `[x.?, true]` (E1003), and since 36dbf25f7f3 the native build refuses it too ("array literal mixes elements of type"). The checker and that native refusal must change in the same commit.
