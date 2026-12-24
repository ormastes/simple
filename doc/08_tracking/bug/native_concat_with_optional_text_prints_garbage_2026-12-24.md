# Native: a declared text? as an operand of + gives "(false, )" or a crash instead of an error

**Status:** open (P1, silent wrong output)

```simple
fn opt(b: bool) -> text?:
    if b: return "q"
    None
fn main():
    val w = opt(true)
    print w + "!"
```

| program, `val w = opt(true)` | interpreter | native, both trees |
|---|---|---|
| `w + "!"`, `opt(true) + "!"` | error: invalid operands for + | `(false, )!` |
| `"s" + w` | the same error | `s(false, )` |
| `w + w`; `w + "!"` with an absent `w` | the same error | crash |
| `var w`, `w += "!"` | the same error | `(false, )!` |
| `if w.is_some(): return w + "!"`, also after `w.?` and an `is_none` return | the same error | `(false, )!` |
| `var n = <i64?>`, `n += 1` | the same error | `(false, 0)` |
| `n + 1` on an `i64?` | the same error | the sum; an absent `n` stops on ef8753b3616 and counts as 0 on 0fc016da2a0 |
| `val w = d.get("k")` of a `Dict<text, text>`, then `w + "!"` | the same error | `v!`; with an absent key `!` |
| `val w = xs.last()`, `val z = w + "!"`, then a test of `w` | the same error | an address |

The exit code is 0 except for the crash.

Wanted (decision 34): the unguarded operand becomes a compile error after a count; until then both lanes open the value and stop when it is absent. The guarded operand is opened. `d.get(k)` is always a `T?` (decision 21, addition 2). The last line is decision 21 rule 3: a checked conversion at that use.

**Not this row:** `val w = xs.last()`, never tested, then `w + "!"`. That `w` is a plain text by decision 21 rule 3, and `q!` is right. Native printed an address on 0fc016da2a0 and is right on ef8753b3616.

Also open: `val w = xs.get(1)`, never tested, then `w + "!"`: native is right (`q!`), the interpreter refuses it.

## What was run

Two trees, the pure-Simple compiler run from source, its interpreter and native LLVM on linux aarch64: 0fc016da2a0 (release/1.0.0 with the join check) and ef8753b3616 (with the native half of decision 21, PR #20467).
