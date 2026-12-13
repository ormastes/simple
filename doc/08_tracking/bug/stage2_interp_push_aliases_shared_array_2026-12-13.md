# Stage 2 interpreter: `push` mutates an array shared with another binding

**Filed:** 2026-12-13 (lane sub4-s2-rss, Fable review of `work/sub4-s2-rss-20261213`)
**Status:** verification_pending (fix landed in #16697; queued as TODO 1232)
**Area:** self-hosted backend interpreter (`src/compiler/70.backend/backend/interpreter_control.spl`, `push`/`append` arm)

On Stage 2 the interpreter keeps a binding's array as a native `[Value]` handle,
and `var c = b` stores the same handle. `push`/`append` grows that handle in
place and writes it back, so every alias grows too. The seed keeps value
semantics.

Reproducer:

```
fn main() -> i64:
    var b = [1, 2, 3]
    var c = b
    c.push(5)
    print "b={b} c={c}"
    0
```

Outputs (2026-12-13; Stage 2 run under `systemd-run --user --scope -p MemoryMax=10G`):

```
seed bin/local/simple:      b=[1, 2, 3] c=[1, 2, 3, 5]
Stage 2 83e5326c1d9ba6ca:   b=[1, 2, 3, 5] c=[1, 2, 3, 5]
```

This predates the lane: old Stage 2 `23f794da` behaves the same. An index store
does not alias, because it copies once and then writes in place only while
`Environment.owns_array` holds. A fix can give `push` the same treatment.

See `stage2_interp_copyout_spec_segv_over_8g_2026-12-13.md`.

## Implementation follow-up

The ordinary result-producing path now detaches before growing the array.
Discarded local pushes with simple arguments reuse storage only while the
environment still records exclusive ownership after argument evaluation.
The integer update loop detaches its destination once before iteration.

A direct Cranelift probe with a reduced Value enum reproduced the legacy
handle mutation and passed shared, owned, re-shared and loop-copy checks
using the production helpers. Four walker cases cover these alias lifetimes.
The rebuilt Stage 2 reproducer and memory measurements remain outstanding.
