# A write from a colon block to an enclosing local differs by lane

Status: open. Decided on 2026-12-23: such a write is refused like any closure
write, first as a warning. The state goes into a class object. Pure-Simple warns
since the change of the same day (`W-CAPTURED-WRITE`); the seed does not yet.

A colon block becomes a lambda argument, and a lambda captures by value.
`capture_write_check.spl` and its seed twin treated the block as a scope and
reported nothing, so the write was lost without a message, or kept.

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

The self-hosted HIR interpreter was not measured. rc.78 native cannot build the
spec: `to_equal` is an unresolved method call, and "cannot materialize lambda for
its declared function slot". With hooks of the same shape in a file with
`fn main`, a `before_each` write to a local on rc.78 native reaches the example
for `xs.push` and is lost for `n = n + 1`.

## The two replacements

Written from `block`, `it`, `before_each` and `after_each`, read in the block, in
a later example and in a function:

| Lane | class object field | module variable |
|---|---|---|
| seed interpreter | kept | kept in a spec; lost between two closures in a file with `fn main` (`seed_interp_module_var_write_lost_between_closures_2026-12-23.md`) |
| seed JIT | kept | kept |
| rc.78 `run` | kept | kept |
| rc.78 native, file with `fn main` | kept | kept |
| rc.78 native, script file | kept (`block` only) | two copies (`native_script_module_var_two_copies_2026-12-23.md`) |

Only the class object holds in every cell that could be measured. Related:
`native_closure_index_write_reaches_captured_array_2026-12-22.md`.
