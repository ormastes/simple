# Seed: `push` on a local `val` array is refused, every other lane accepts it

**Status:** FIXED 2026-12-25 (P2): both checks are removed, for lists, byte lists and dictionaries; `xs = other` on a `val` stays refused.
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

## Repair, 2026-12-25

The refusals in the HIR lowering and in the interpreter are gone together. They stood for lists, byte lists and
dictionaries; the refusal on a frozen byte list stays, because it follows the value and not the `val`. Tests:
`src/compiler_rust/driver/tests/val_collection_contents.rs` (every method and the index store, value read afterwards, both
lanes; a new value for the name refused) and `test/01_unit/compiler/seed_jit_closure_array_val_push_spec.spl` with its
prevention spec. The opposite row, `seed_jit_accepts_pop_on_immutable_val_array_2026-12-24`, is closed as not a fault.
