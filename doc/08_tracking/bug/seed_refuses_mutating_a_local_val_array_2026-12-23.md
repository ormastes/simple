# Seed: `push` on a local `val` array is refused, every other lane accepts it

**Status:** OPEN (P2)
**Date:** 2026-12-23

`val` fixes the binding, not the contents (decision 23; Decision #3 "mutable-by-default collections",
`doc/02_requirements/language/memory/mutable_by_default.md`). The seed refuses some of the changes, and its two modes differ:

| `val a = [4, 5]`, then | seed interpreter | seed JIT |
|---|---|---|
| `a.push(6)`, local | refused | refused, E1003 |
| `a.append(6)`, local | refused | not run |
| `a.pop()`, `a.remove(0)`, local | refused | accepted |
| `a[0] = 9`, local | accepted | not run |
| `cut(a)`, where `cut` calls `pop` | accepted | not run |
| `a.push(6)`, array of the module | accepted | not run |
| `a.pop()`, array of the module | accepted | accepted |

"cannot call mutating method 'push' on immutable array 'a'". Self-hosted rc.78 `run` accepts the push (coordinator's measurement), and the
native lowering of the tip accepts `pop` on a module `val`.

Places: `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs:3245` (todo 1002) and
`src/compiler_rust/compiler/src/interpreter_helpers/patterns.rs:2064`. Repair: remove both checks.

No compiler fact may rest on `val`: `native_bounds_check_dropped_after_call_shrinks_array_2026-12-23` removed the one that did.
