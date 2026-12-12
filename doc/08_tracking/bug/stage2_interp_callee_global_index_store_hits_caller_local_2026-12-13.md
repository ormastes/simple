# Stage 2 interpreter: a callee's store to a global lands in the caller's local

**Filed:** 2026-12-13 (lane sub4-s2-rss, Fable review)
**Status:** open
**Severity:** P1 (silent wrong value)
**Area:** self-hosted backend interpreter, `Environment` name resolution
(`src/compiler/70.backend/backend/env.spl` `resolve_binding`/`lookup`)

Call frames push scopes onto one shared scope stack, and names resolve
innermost-first. The callee therefore sees the caller's locals (dynamic
scoping). If a function writes to a module global `a` while its caller has a
local named `a`, the write lands in the caller's local and the global does not
change.

```
var a: [i64] = [1, 2, 3]
fn touch():
    a[0] = 50
    a[1] = 60
fn e1():
    var a = [7, 8, 9]
    a[0] = 1
    touch()
    ...
# seed:    local=[1, 2, 3]  g=[50, 60, 3]
# Stage 2: local=[50, 2, 3] g=[50, 2, 9]
```

The bug predates this lane: old Stage 2 `23f794da` and new `83e5326c` behave
the same. Probe `p3.spl` (`e1`). It is worse than the `push` aliasing bug,
because the write is redirected to a different variable. A fix needs a frame
base for lookups, so a callee resolves only its own scopes and then globals.
