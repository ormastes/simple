# A write from a colon block to an enclosing local differs by lane

Status: open. How such a write is to be treated is waiting for a decision.

A colon block becomes a lambda argument, and a lambda captures by value.
`capture_write_check.spl` and its seed twin treat the block as a scope and
report nothing, so the write is lost without a message, or kept.

```simple
fn block(name: text, body: fn()):
    body()

fn main():
    var n = 1
    var xs = [1]
    var d: Dict<text, i64> = {"a": 1}
    var p = P(x: 1)          # struct
    val c = C(x: 1)          # class
    block "b":
        n = n + 1
        xs.push(2)
        xs[0] = 7
        d["k"] = 2
        p.x = 9
        c.x = 9
    print "n={n} xs={xs.len()},{xs[0]} d={d.len()} p={p.x} c={c.x}"
```

Outer values after the block, measured on 2026-12-23 (linux_aarch64, seed
`471f3e4839dc`, rc.78):

| Lane | n | xs length, xs[0] | d length | p.x | c.x |
|---|---|---|---|---|---|
| run in place would give | 2 | 2, 7 | 2 | 9 | 9 |
| seed, `SIMPLE_EXECUTION_MODE=interpreter` | 1 | 1, 1 | 1 | 1 | 9 |
| seed, `SIMPLE_EXECUTION_MODE=jit` | 1 | 1, 1 | 2 | 1 | 9 |
| rc.78 `run` | 1 | 1, 1 | 1 | 1 | 9 |
| rc.78 native-build (LLVM) | 1 | 2, 7 | 2 | 9 | 9 |

In a spec, with the locals declared in `describe`:

| Write in | seed, both modes | rc.78 `run` |
|---|---|---|
| `it` or `context`, read afterwards in `describe` or the next `it` | lost | lost |
| `before_each`, read in the example | visible, fresh for each example | lost |
| `after_each`, read in a later example | visible (`after_each_capture_writeback_spec`) | not measured |

Not measured: a native build of the spec (it did not finish in the time limit)
and the self-hosted HIR interpreter.

A class object or a module variable is not affected. Related:
`native_closure_index_write_reaches_captured_array_2026-12-22.md`.
