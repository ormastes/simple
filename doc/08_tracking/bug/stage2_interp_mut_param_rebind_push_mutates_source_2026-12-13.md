# Stage 2 backend interpreter: `xs = ys; xs.push(9)` on a mut parameter mutates ys

**Filed:** 2026-12-13 (lane sub4-s2-alias, Fable review ruling)
**Status:** fixed (2026-12-14, branch work/sub4-s2-push-own-20261213; see bug db close_evidence row)
**Area:** self-hosted backend interpreter, `src/compiler/70.backend/backend/env.spl`

Pre-existing class (push grew every array in place before ownership
tracking). `assign`/`store_binding` do not clear the parameter's
`push_inplace` entry, so after `xs = ys` the push still grows in place, now on
the array `ys` (and the caller's `q`) holds.

```
fn rebind_push(mut xs: [i64], ys: [i64]) -> i64:
    xs = ys
    xs.push(9)
    0

fn main() -> i64:
    var p = [1]
    var q = [7, 8]
    rebind_push(p, q)
    print "hole2: q={q} p={p}"
    0
```

```
seed bin/local/simple:      hole2: q=[7, 8, 9] p=[1]
Stage 2 0ae99ff3:           hole2: q=[7, 8, 9] p=[7, 8, 9]
```

Expected (arrays are values): `q=[7, 8] p=[7, 8, 9]`. The seed is wrong here
too (it also drops the copy-out). A fix: clear the entry when the parameter is
rebound, without clearing it on the push's own store.

Probe: `~/.claude/handover/sub4-20261213/mut_holes_probe.spl`.
