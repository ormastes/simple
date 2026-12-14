# Interpreter: `ts.get(b)` with a `u8` index answers None

Status: OPEN, P2 (db row `BUG-INTERP-ARRAY-GET-U8-INDEX-NONE-20261209`).
Found 2026-12-09 by the index-source probe for
`llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md`.

```simple
fn u8_get(ts: [text], b: u8) -> text:
    ts.get(b) ?? "<none>"
# u8_get(ts, 8): interpreter <none>; JIT, Cranelift native, LLVM native e8
val bytes: [u8] = [8, 1]
# ts.get(bytes[0]): interpreter <none>; compiled lanes e8
```

The compiled lanes answer by index. The interpreter's array `get` appears to
accept only an `i64` index value, so a `u8` value misses. The same happens
on release/1.0.0 `f49dc387f90`.
