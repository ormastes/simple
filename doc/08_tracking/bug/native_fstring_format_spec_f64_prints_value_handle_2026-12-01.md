# Native: `"{x:.2}"` on an f64 prints `<value:0x...>` instead of the number

Date: 2026-12-01. Found by: Lane K2 (`work/perf-interp-string-drops-20261201`).
Status: fixed on branch (see update below). Severity: wrong output (native AOT and JIT).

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

## Update 2026-12-01 (Lane O, `work/fix-f64-contains-format-20261201`): FIXED on the branch

Status: fixed on the branch, pending review. The likely cause above was half
of it. There were three defects, and the JIT lane (`simple run`) had them too:

1. **Value unboxed.** The generic builtin path in
   `mir/lower/lowering_expr_builtin.rs` passed the raw int/float word. It now
   boxes arg 0 of `rt_value_format_string` by static type through
   `box_arg_for_any_param`, the same helper `{expr}` effectively uses. Without
   that, `{i:5}` also printed a denormal, not just f64.
2. **Spec text never reached the runtime.** HIR emits
   `rt_value_format_string(value, spec)` with the spec as a text handle, but
   both runtimes take `(value, spec_ptr, spec_len)`. The name was missing from
   the codegen text-arg table (`codegen/instr/calls.rs` `text_arg_indices`;
   the LLVM lane reaches it through its fallback), so the length arrived as 0
   and every spec was ignored (`.2f` == `.2` == no spec).
3. **Engines disagreed on `.N` without a type code.** The interpreter
   truncated the display text (`3.14159:.2` -> `3.`, NaN -> `Na`). The C
   runtime took the last spec character as the type, so `.2` had type `'2'`.
   The rule is now the same in all three: a float with a precision and no type
   code is fixed point (`.2` == `.2f`, as the stdlib's `"{ms:.2} ms"` call
   sites expect). Other values keep precision-as-truncation.

The C `rt_value_format_string` (`src/runtime/runtime_native.c`) now parses
the same grammar as the Rust twin `format_runtime_value`:
`[[fill]align][sign][#][0][width][,|_][.precision][type]`. Default alignment
is left; zero-pad goes after the sign. NaN prints as `NaN` and infinities as
`inf`/`-inf` (not printf's `nan`). `-0.0` keeps its sign. `e` prints a Rust
exponent (`3.14e0`). The Rust `format_fixed` no longer prints `-NaN` and now
keeps the sign of `-0.0`.

Evidence: the spec `test/01_unit/bugs/f64_contains_and_format_spec_spec.spl`
runs on the interpreter under the test runner (green; base 7/12). The probe
`test/01_unit/bugs/f64_contains_and_format_probe.spl` gives the JIT (`run`) and
native (`compile --native`) evidence: green with the rebuilt seed. On base it
failed 21 checks on JIT and native, and 10 on interpret. Only the Cranelift
lane was exercised; the LLVM lane reaches the text split only through its
fallback to the Cranelift table and is untested.

Behaviour change on compiled lanes: `.N` with no type code now truncates ints
and text, as the interpreter already did (`{s:.3}` -> `abc`). The pure-Simple
compiler does not lower `{expr:spec}` to `rt_value_format_string`, so
`50.mir/text_extern_abi.spl` gained no entry.

The C default arm releases its `rt_to_string` temporary after copying it,
so `{i:5}` does not leak a string per call.

Not covered: an `i64` beyond 61 bits is still boxed with `BoxInt` here
(truncating, as the `{expr}` arm notes). The C path truncates text by bytes
and can split a UTF-8 sequence; the Rust twin backs off to a char boundary.
