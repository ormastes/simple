# Seed: three silent wrong-value defects met while rewriting PureDatabase

Status: open. Measured 2026-12-22 with the Rust seed `bin/local/simple` (aarch64 Linux).
JIT = `SIMPLE_JIT_STRICT=1`, interpreter = `SIMPLE_EXECUTION_MODE=interpreter`.

```simple
class Holder:
    items: [i64]
    flag: bool
struct Leaf:
    left: text?

val h = Holder(items: [1, 2], flag: false)
var x: [i64] = []
x = h.items
x[1] = 88
print "{h.items[1]}"                    # want 2

val n = Leaf(left: None)
val b = Holder(items: [], flag: n.left.?)
print "{b.flag}"                        # want false

fn p(a: i32) -> i32:
    if a > 0: return 9
    -1
print "{p(1)}"                          # want 9
```

| # | Defect | JIT | Interpreter |
|---|---|---|---|
| 1 | `x = obj.arrayField` (assignment, not `var x = ...`) shares storage, so a write to `x` changes the field | 88 | 2 (right) |
| 2 | `opt.?` on an absent option stored in a `bool` field | `true` | `nil` |
| 3 | A line starting with `-1` continues the `return 9` line above it, giving `9 - 1` | 8 | 8 |

All three are silent. In PureDatabase they showed as column defaults changed by
an INSERT, `SUM(x)` computed as `SUM(DISTINCT x)`, and `MATCH` run as `LIKE`.

Workarounds used in `src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/`:
copy with `var x = obj.field`; `var b = false` then `if opt.?: b = true`; write
`return -1`. Remove them once fixed.
