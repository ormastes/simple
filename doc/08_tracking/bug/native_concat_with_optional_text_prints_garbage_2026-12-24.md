# Native: text? + text gives a raw number or "(false, )" instead of an error

**Status:** open (P1, silent wrong output)

```simple
fn opt(b: bool) -> text?:
    if b: return "q"
    None
fn main():
    val w = opt(true)
    print w + "!"
```

| program | interpreter | native |
|---|---|---|
| `opt(true)`, bound, then `w + "!"` | error: invalid operands for + | `(false, )!` |
| `xs.last()` of a `[text]`, bound, then `w + "!"` | `q!` | `206005083739553!` |
| the same, `s + w` | `sq` | `s201432770170289` |
| the same, `o = o + w` | `sq` | `s195043357949361` |
| `d.get("k")` of a `Dict<text, text>`, bound, then `w + "!"` | error: invalid operands for + | `v!` |

The number is an address and changes from run to run. The exit code is 0.

By decision 34 a `T?` is not a `T`: every line above has to be refused, best at compile time. Two repairs: native must never print the address, and the interpreter must not accept the `last` form.

## What was run

Measured on 0fc016da2a0 (release/1.0.0 with the join check), the pure-Simple compiler run from source: its interpreter, and native LLVM on linux aarch64.
