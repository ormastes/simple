# HIR: `pop`, `first`, `last` in an untested binding stop although the binding goes to a `T?` place

**Status:** open
**Severity:** P2, a wrong stop with a message
**Found:** 2026-12-24, review 144 of 99202c640ee; the same on release a36bddec0b3

```
fn or7(x: i64?) -> i64: x ?? 7
fn main():
    var a: [i64] = []
    val p = a.pop()
    print or7(p)          # 7; the self-hosted compiler stops with "pop on empty array"
```

Decision 21, addition: a use in a place declared `T?` is a use as an optional, like a presence test.

These forms still stop. The receiver is a variable, a field or an element (`_ea_is_plain_place`), the method is
`pop`, `first` or `last`, and the binding `p`, which no presence test names, goes to:

- a `T?` parameter: `f(p)`
- a `T?` field: `H(k: p)`
- a `T?` result, as the tail or with `return`; also `val p = self.xs.pop()` and then `p` in a `T?` function
- a typed binding: `val q: i64? = p`

Right already: `get(i)`, and `pop`, `first`, `last` on the result of a call (`ml().first()`).

Cause: `_maybe_emit_empty_accessor_guard` and `_ea_stmts_test` in `block_and_asm_lowering.spl` run on the parsed
statements, before types are known. They know the presence tests by name and cannot see that a place is `T?`.
Native code decides with a second walker, `hir_optional_use_symbols_v1` in `src/compiler/20.hir/presence_tested_symbols_v1.spl`,
which knows the types; the guard statement is emitted before it is asked.

Repair (rule 5 of decision 21, the rule lives once in HIR): decide after the function's body has its types, write the
type of the binding there, and drop both the guard and the call from MIR. Until then
`array_accessor_absent_native_spec.spl` pins the cases in which the two walkers agree.
