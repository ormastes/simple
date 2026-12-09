# Compiled lanes: `i += k` with an untyped `k` adds the tagged word

Status: OPEN, P2 (db row `BUG-COMPILED-COMPOUND-ADD-ASSIGN-UNTYPED-RHS-TAGGED-20261209`).
Found 2026-12-09 by the index-source probe for
`llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md`.

```simple
fn u_addassign(ts: [text], k) -> text:
    var i = 1
    i += k
    ts.get(i) ?? "<none>"
# u_addassign(ts, 7): interpreter e8; JIT, Cranelift native, LLVM native <none>
```

`i` is typed i64 from `1`, but `k` is an untyped parameter that holds a
TAGGED word, so `i` becomes 1 + (7 << 3) = 57. The plain `1 + k` form is
right on every lane, so only the compound-assignment lowering misses the
decode. This was wrong on release/1.0.0 `f49dc387f90` as well.
