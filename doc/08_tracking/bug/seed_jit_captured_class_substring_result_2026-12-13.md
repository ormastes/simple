# Seed JIT returns the wrong text length for a captured class method

**Status:** FIXED (P2). Projected from the recorded tracker disposition.

The class's authored `substring` method returns its original three-byte field.
Calling it on an instance captured by a local lambda reports `-1` for the result's
length. Constructing the receiver inside the lambda reports `3`.

The strict Cranelift JIT reproduced `captured=-1 constructed=3` on release seed
`8cf03488beb`. The issue was also observed on the earlier release control and
with the scoped #16640 candidate. This uses `.len()`, so it exercises a different
path from the `.length` field access repaired by #16633.

Run this fixture on the seed in strict Cranelift JIT mode. Both lengths should
be three.

```simple
class Shadow:
    s: text
impl Shadow:
    fn substring(self, start: i64) -> text:
        self.s
fn captured(sc: Shadow) -> i64:
    val cut = \unused:
        return sc.substring(1)
    val t = cut(0)
    t.len()
fn constructed(w: text) -> i64:
    val cut = \unused:
        return Shadow(s: w).substring(1)
    val t = cut(0)
    t.len()
fn main() -> i64:
    val w = "x" + "yz"
    val sc = Shadow(s: w)
    val a = captured(sc)
    val b = constructed(w)
    print("captured={a} constructed={b}")
    0
```

## 2026-12-13 · Direct compiler regression

The original probe returned -7 for ten times the captured length plus the
constructed length. Renaming the method or first assigning the captured
receiver to a local restored 33. Closure inlining forwarded an integer-typed
capture load into method dispatch. MIR now preserves the class type on that
load while retaining the word-sized closure slot.

A separate text control showed that an untyped lambda index of 1 produced an
empty slice where a literal 1 produced two bytes. Builtin substring lowering
now decodes explicit bounds through the normal integer argument conversion.
The direct Cranelift tests check both receiver lengths separately, the
authored text result, and builtin start and end arguments. Both tests passed
in focused runs. The SSpec wrappers require a self-hosted CLI.
