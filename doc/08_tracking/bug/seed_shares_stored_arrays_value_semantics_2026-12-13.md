# Seed interpreter shares arrays stored into containers

**Filed:** 2026-12-13 (lane sub4-s2-rss, Fable review)
**Status:** fixed for the recorded array stores on the Cranelift path
**Area:** Rust seed interpreter (`src/compiler_rust/compiler/src/interpreter`)

The seed keeps one shared array object when an array is stored into any of the
following, so later writes through the original binding show up in the stored
copy:
- a struct field
- an array element
- a dict value
- `Some(..)`
- a rebinding assignment (`last = a`)
- an element store (`w[j] = r`)

Stage 2 keeps value semantics in every one of these cases.

Reproducer:

```
struct P:
    arr: [i64]

fn wrap(a: [i64]) -> [i64]?:
    Some(a)

fn main() -> i64:
    var a = [1, 2, 3]
    a[0] = 10
    val p = P(arr: a)
    val outer = [a]
    val d = {"k": a}
    val o = wrap(a)
    var last = [0]
    last = a
    a[1] = 20
    var w = [[0, 0]]
    var r = w[0]
    r[0] = 5
    w[0] = r
    r[1] = 99
    var shown = [0]
    if val q = o:
        shown = q
    print "a={a} p={p.arr} outer={outer[0]} d={d["k"]} some={shown} last={last} w={w}"
    0
```

Outputs (2026-12-13; Stage 2 run under `systemd-run --user --scope -p MemoryMax=10G`):

```
seed bin/local/simple:
a=[10, 20, 3] p=[10, 20, 3] outer=[10, 20, 3] d=[10, 20, 3] some=[10, 20, 3] last=[10, 20, 3] w=[[5, 99]]
Stage 2 83e5326c1d9ba6ca:
a=[10, 20, 3] p=[10, 2, 3] outer=[10, 2, 3] d=[10, 2, 3] some=[10, 2, 3] last=[10, 2, 3] w=[[5, 0]]
```

Every container value was captured before `a[1] = 20` (and `w[0] = r` before
`r[1] = 99`), so the correct value is `[10, 2, 3]` (and `[[5, 0]]`), which is
what Stage 2 prints.

The same sharing explains the seed's `[7, 7, 7]` for `g[bump()] = 1` where
`bump` rebinds `g`: new Stage 2 gives `[1, 7, 7]`. See the evaluation-order
section of `stage2_interp_copyout_spec_segv_over_8g_2026-12-13.md`.
`interpreter_array_index_store_alias_direct_spec` pins only the part every
engine agrees on.

## Engine isolation and repair on 2026-12-13

The original fixture preserves all six values in direct interpreter evaluation.
Direct Cranelift execution reproduced the shared values above. MIR now snapshots
array values when storing them into mutable containers, and tracks source writes
and proven ownership transfers for struct construction. The assignment path
also checks destination writes. A caller passing a written array to a typed
by-value struct factory protects the borrowed argument.

The regressions cover the reported stores, repeated rows, push, writes through
a rebound destination, a field projection, a nested destination and a returned
struct. The snapshots are shallow. This change does not claim deep-copy
semantics for arbitrary nested aggregates or address the separate global
index evaluation order issue. Read-only struct updates and proven transfers
retain zero-copy regression checks. Allocations for escaping snapshots still
depend on the runtime allocation lifetime tracked by TODO 1001.
