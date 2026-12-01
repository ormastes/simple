# Native: `"{x:.2}"` on an f64 prints `<value:0x...>` instead of the number

Date: 2026-12-01. Found by: Lane K2 (`work/perf-interp-string-drops-20261201`).
Status: open. Severity: wrong output (native AOT only).

## Repro

```simple
fn main():
    val fl = 3.14159
    print "fmt {fl:.2}|{fl}"
```

Built with the Rust seed `compile --native` (base `cf4ce739c5c`, seed sha256
`38236c2820f4...`; the Lane K2 seed `c6d487083fb3...` prints the same):

```
fmt <value:0x400921f9f01b866e>|3.14159
```

Expected `fmt 3.14|3.14159`. The plain `{fl}` piece is right; only the
format-spec piece is wrong. `0x400921f9f01b866e` is the raw IEEE-754 bit
pattern of 3.14159.

## Likely cause

HIR lowers `{x:spec}` to `rt_value_format_string(x, "<spec>")`
(`src/compiler_rust/compiler/src/hir/lower/expr/literals.rs`, `lower_fstring`).
`rt_value_to_string` boxes a native f64 with `BoxFloat` first
(`src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs`, the
`rt_value_to_string` arm), but `rt_value_format_string` goes through the
generic builtin path, which passes the raw f64 word. The C runtime
(`src/runtime/runtime_native.c`, `rt_value_format_string`) then renders it as
an untagged value. Not verified beyond the output above.
