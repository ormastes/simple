# Interpreter: a `None` arm written first takes a present option of inferred type

**Status:** VERIFICATION PENDING (P1)
**Date:** 2026-12-24

```
val p = Some(4)
match p:
    case None: "none"
    case Some(x): "some {x}"
```

Self-hosted `run` answers "none", and nothing is reported. The same for `match xs.last()` on `[1, 2]`, for a tested binding of
`pop()` and for an untyped parameter. The seed answers "some 4" and "some 2".

Right, with `None` first or not: a parameter `p: i64?` and the result of a call declared `-> i64?`. The fault needs a scrutinee
whose type is inferred.

Native code is right: the same forms built with the CI phase 1 binary of a2042e517fe answer correctly, so the fault is the
interpreter's alone.

Seen on the CI phase 1 binary of a2042e517fe and on `bin/stage2-simple` (efde393263a). It is older than the change of `pop`,
`first` and `last` to an option (8acb645bd47).

Cause: over a scrutinee without a declared option type, HIR lowering gives the bare `None` arm as a binding named `None`.
`eval_match` let a binding take every value. Now such an arm is skipped over a present option.

A stored nil was the other half. `last`, `pop`, `first`, array `get` and dict `get` answered a stored `None` of a `[T?]` as
absent (decision 38, 893697c2449) but a stored nil as `Some(nil)`. With `Some` first or `if val` that answered "some"; with
`None` first it answered "none" only through this fault:

```
var xs: [i64?] = [Some(5), nil]
match xs.last():
    case None: "none"
    case Some(x): "some"
```

The five reads now answer a stored nil as absent too. An untested `val p = xs.last()` on a non-empty array does not stop
with "last on empty array": it gets the stored nil or `None`. Of 126 programs (the five reads, stored `Some`, `None`, nil,
both arm orders, `match` and `if val`) the release tip equals the seed interpreter in 84; the 42 others were all a stored nil.

Not covered: `None` inside a tuple, array or field pattern; `Some(None)` over `Some(Some(4))`; the arm `None | nil`;
`case None if g` (E-NARROW-001); a bare value in an untyped parameter or in `val p: i64? = 5` with `None` first.

Reproducer: `test/01_unit/compiler/backend/interpreter_none_arm_first_spec.spl`. Before: 0 of 3. After: 3 of 3, on the
interpreter source run by the seed. No compiled binary has the fix yet.
