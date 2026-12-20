# Interpreter: `ts.get(b)` with a `u8` index answers None

Status: RESOLVED (verified 2026-12-17 on `origin/release/1.0.0` @ `17287913dbf`), P2 (db row `BUG-INTERP-ARRAY-GET-U8-INDEX-NONE-20261209`).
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

## Resolution (2026-12-17 verification)

- Fixed in `src/compiler_rust/compiler/src/interpreter_method/collections.rs` (`"get" | "at"` now handles `Value::UInt { value, .. }`), matching `src/compiler/10.frontend/core/interpreter/_EvalOps/call_method_eval.spl`.
- Regression test `test/01_unit/compiler/95.interp/array_get_u8_index_spec.spl` passes on `origin/release/1.0.0 @ 17287913dbf` via `--mode=interpreter`: **1 passed, 0 failed** (`1135ms`).
