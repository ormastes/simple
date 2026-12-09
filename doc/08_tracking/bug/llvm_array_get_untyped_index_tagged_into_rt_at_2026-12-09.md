# LLVM native: `Array.get` with an untyped index reads a tagged word as a raw index

Status: OPEN, P1 (db row `BUG-LLVM-ARRAY-GET-UNTYPED-INDEX-TAGGED-INTO-RT-AT-20261209`).
Found 2026-12-09 while fixing
`cranelift_inline_text_len_array_get_raw_index_2026-12-09.md`.

## Repro

```simple
fn g(xs: [text], k) -> text:
    xs.get(k) ?? "<none>"

fn h(xs: [text], ks) -> text:
    var acc = ""
    for k in ks:
        acc = acc + (xs.get(k) ?? "<none>") + ","
    acc

fn main():
    val ts: [text] = ["e0", "e1", "e2", "e3", "e4", "e5", "e6", "e7", "e8", "e9"]
    print "untyped_param8={g(ts, 8)}"
    print "untyped_param3={g(ts, 3)}"
    val ks: [i64] = [8, 1, 3]
    print "erased_for={h(ts, ks)}"
    val f = \k: ts.get(k) ?? "<none>"
    print "lambda8={f(8)}"
```

| lane | untyped_param8 | untyped_param3 | erased_for | lambda8 |
|---|---|---|---|---|
| interpreter, Cranelift JIT, Cranelift native | e8 | e3 | e8,e1,e3, | e8 |
| LLVM native + C bundle | `<none>` | `<none>` | `<none>,e8,<none>,` | `<none>` |

Measured on aarch64 Linux, release/1.0.0 `f49dc387f90` and on the
`work/cranelift-inline-get-20261209` fix. Index 1 reading e8 is a silent
wrong element, not just a miss.

## Diagnosis

#15669 routes every statically-Array `get` on LLVM to the raw-index `rt_at`
(`llvm_get_owner_is_array`). An index whose static type is erased (an untyped
parameter, a lambda parameter, an element of an untyped collection) holds a
TAGGED RuntimeValue, so `rt_at` reads tagged 8 as 64 (None) and tagged 1 as
8 (e8). The seed before #15669 sent these to `rt_get`, which reads a tagged
index, so this is probably a regression from #15669. That was not confirmed
on a pre-#15669 LLVM build.

## Fix direction

Gate `rt_at` on an int-typed index, as Cranelift does
(`array_get_index_is_raw_int`), and keep `rt_get` for an untyped index. This
first needs LLVM's `build_vreg_types` to type runtime-call results
(`rt_array_len`, `rt_typed_words_i64_at`, builtin `len`), or the shapes
#15669 fixed (`xs.get(xs.len() - 1)`) regress. That is the same work as the
P2 `erased_receiver_get_untyped_runtime_index_raw_2026-12-09.md`.
