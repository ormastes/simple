# Native: an optional tuple member that comes from an `if` expression prints an address

Status: open. Severity: P1, silent wrong value.
Found 2026-12-25 on release a442374706c (compiler sources on seed-new, LLVM, C runtime, linux x86_64).

```
fn main():
    val none_text: text? = None
    var o = (none_text, 0)
    for x in ["a", "b"]:
        o = (if o.0 == None: Some(x) else: o.0, o.1 + 1)
    print "looptupopt {o.0 ?? "none"} {o.1}"   # interpreter: a 2   native: 98878978345152 2
    val t = (none_text, 1)
    print "plain {t.0 ?? "none"}"               # right: none
    val u = (Some("q"), 1)
    print "some {u.0 ?? "none"}"                # right: q
```

The same value as a fold accumulator
(`["a", "b"].fold((none_text, 0), \a, x: (if a.0 == None: Some(x) else: a.0, a.1 + 1))`)
is wrong in the same way; the fold is lowered as this loop since the repair of
native_fold_compound_accumulator_wrong_2026-12-24, so that row does not cover it.

Not looked for yet: whether the member loses its option when the tuple is built
from the `if` value, or when `o.0` is read back.
