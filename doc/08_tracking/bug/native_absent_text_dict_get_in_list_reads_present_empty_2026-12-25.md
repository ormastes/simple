# Native: `[d.get("q"), "w"]` with a missing key holds a present ""

**Status:** open
**Severity:** P1
**Found:** 2026-12-25

Element 0 of the list reads as a present empty text instead of an absent one; `d` is a dictionary of texts. No message, a wrong value. The interpreter is right.

```simple
fn j() -> text:
    val d: Dict<text, text> = {"a": "b"}
    val c = [d.get("q"), "w"]
    if val v = c[0]: return "present [{v}]"
    "absent"
fn main(): print j()
```

```text
native: present []
interpreter: absent
```

Measured 2026-12-25 on cc59b10c83a; in the review of 36dbf25f7f3 (review197-tip.md) the same on 0a26fa6a5e4.
