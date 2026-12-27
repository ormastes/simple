# Native: a nil element of a `list` prints as empty text

**Status:** VERIFICATION_PENDING (2026-12-27; fixed in 3c9aad8812a, awaiting rebuilt Stage-4 RC binary)
**Date:** 2026-12-23

```
fn show(d: list) -> text:
    "{d[0]} {d[1]}"
print show([nil, 5])      # native: " 5", interpreter: "nil 5"
```

The seed interpreter and native lowering take the list in safe code as well. `rt_to_string` of the C runtime gives empty text for the nil word,
and other callers may rely on it, so count them before a change there.

Measured again on 2026-12-24 on the merge of `work/rel100-list-any-land-c21f` with release 2f27e95dcbb: the same.
