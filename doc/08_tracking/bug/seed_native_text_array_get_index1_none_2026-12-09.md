# Seed native-build: `[text].get(i)` returns None for i >= 1

Status: OPEN, P1 (db row `BUG-SEED-NATIVE-TEXT-ARRAY-GET-INDEX1-NONE-20261209`). Found 2026-12-09 while measuring the HIR stage hand-off follow-up
(`hir_pool_worker_store_stacked_on_lowering_scope_2026-12-09.md`); worked
around there by direct indexing.

## Repro

Rust seed `c688899df5f4d1b1` (`seed-rt/simple`), `native-build --backend llvm
--runtime-bundle core-c-bootstrap --mode dynload --source src/lib
--entry-closure`, tree release/1.0.0 `cc69c198833` + #15590:

```simple
fn main():
    var f: [text] = []
    f.push("x")
    f.push("y")
    print("get0={f.get(0) ?? \"<none>\"} get1={f.get(1) ?? \"<none>\"} some1={f.get(1).is_some()} idx1={f[1]}")
    val g: [text] = ["p", "q"]
    print("lit get1={g.get(1) ?? \"<none>\"}")
```

Output:

```
get0=x get1=<none> some1=false idx1=y
lit get1=<none>
```

Expected `get1=y`, `some1=true`, `lit get1=q`. Index 0 and `f[1]` are right.

## Impact

A stage2 built by the seed from code that reads a header with
`fields.get(i) ?? ""` silently took the "absent" branch: every HIR pool
hand-off of the follow-up was refused (`stage hand-off unreadable`, 263/263
rows PASS+UNCACHED on test_runner_new) while the interpreter spec passed
13/13 on the seed and a stage2-built native probe of the same code passed.
Any seed-built code using `.get(i)` on a `[text]` with i >= 1 is affected.

## Not done

Not root-caused (seed native lowering of `Array.get` vs the runtime's
tagged-Option layout is the first place to look); not checked for element
types other than `text`.

The repro links the C runtime bundle (`core-c-bootstrap`), so the fault may
be the C `rt_get` / `rt_array_at` Option path rather than the seed's
lowering. Compare `array_get_contract_drift_crypto_2026-10-18` (db row
`array_get_contract_drift_crypto_2026-10-18`, same `.get` Option contract,
fixed on ARM64). A fix lane should also test `[i64]` and struct elements.
