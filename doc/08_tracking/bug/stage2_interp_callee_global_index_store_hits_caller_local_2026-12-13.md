# Stage 2 interpreter: a callee's store to a global lands in the caller's local

**Filed:** 2026-12-13 (lane sub4-s2-rss, Fable review)
**Status:** open
**Severity:** P1 (silent wrong value)
**Area:** self-hosted backend interpreter, `Environment` name resolution
(`src/compiler/70.backend/backend/env.spl`, `resolve_binding`/`lookup`)

Call frames push scopes onto one shared scope stack, and names resolve
innermost-first, so a callee sees its caller's locals (dynamic scoping). When a
function reads or writes a module global `a` while some caller up the stack
has a local named `a`, the access hits that local instead. The real global is
never written.

Reproducer:

```
var a: [i64] = [1, 2, 3]

fn touch():
    a[0] = 50
    a[1] = 60

fn read_g() -> [i64]:
    a

fn caller():
    var a = [7, 8, 9]
    touch()
    print "in caller: local={a} read_g()={read_g()}"

fn main() -> i64:
    caller()
    print "after caller: global={read_g()}"
    0
```

Outputs (2026-12-13; Stage 2 run with
`systemd-run --user --scope -p MemoryMax=10G <bin> run global_store.spl`):

```
seed bin/local/simple:
in caller: local=[7, 8, 9] read_g()=[50, 60, 3]
after caller: global=[50, 60, 3]

Stage 2 83e5326c1d9ba6ca:
in caller: local=[50, 60, 9] read_g()=[50, 60, 9]
after caller: global=[1, 2, 3]
```

On Stage 2, `touch()` writes the caller's local and `read_g()` reads the
caller's local. Once the caller returns, the global still holds its initial
`[1, 2, 3]`: the stores were lost. The seed gives the expected result.

This predates the lane: old Stage 2 `23f794da` has the same resolution order.
A fix needs a frame base for lookups, so that a callee resolves only its own
scopes and then the globals.
