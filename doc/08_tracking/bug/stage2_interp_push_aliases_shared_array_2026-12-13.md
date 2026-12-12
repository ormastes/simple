# Stage 2 interpreter: `push` mutates an array shared with another binding

**Filed:** 2026-12-13 (lane sub4-s2-rss, Fable review of `work/sub4-s2-rss-20261213`)
**Status:** open
**Area:** self-hosted backend interpreter (`src/compiler/70.backend/backend/interpreter_control.spl`, `push`/`append` arm)

On Stage 2 the interpreter keeps a binding's array as a native `[Value]` handle,
and `var c = b` stores the same handle. `push`/`append` grows that handle in
place and then writes it back, so every alias grows too. The seed keeps value
semantics.

```
var b = [1, 2, 3]
var c = b
c.push(5)
# seed:    b=[1, 2, 3]     c=[1, 2, 3, 5]
# Stage 2: b=[1, 2, 3, 5]  c=[1, 2, 3, 5]
```

The bug predates this lane: old Stage 2 `23f794da` and new `83e5326c` behave
the same. Probe `p2.spl` (`d5`), from the Fable review scratch.

An index store does not alias, because it copies once and then uses the
in-place path guarded by `Environment.owns_array`. A fix can give `push` the
same treatment: grow in place only when the binding owns the array, and copy
otherwise.

See `stage2_interp_copyout_spec_segv_over_8g_2026-12-13.md`.
