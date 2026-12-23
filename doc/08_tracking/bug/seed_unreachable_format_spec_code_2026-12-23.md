# Rust seed: the code that formats a value by a spec is unreachable

- **Date:** 2026-12-23
- **Status:** OPEN
- **Severity:** P3
- **Component:** Rust seed (parser, HIR, MIR, code generation, runtime) and the C runtime

The seed keeps `{x:.2f}` and the other Python-style specs as text
(`python_style_format_specs_literal_on_self_hosted_2026-12-23`). So the lexer
never makes an `ExprWithFormat` token, and nothing calls
`rt_value_format_string`. The code is still there.

## What a removal meets

- `ExprWithFormat` in the parser (`token.rs`, `ast/nodes/core.rs`) and in every
  pass that matches on it: `git grep -l ExprWithFormat` gives the files.
- `src/compiler_rust/parser/src/expressions/primary/i18n.rs:131` still builds
  `FStringPart::ExprWithFormat` from the token.
- `rt_value_format_string`: `src/compiler_rust/runtime/src/value/sffi/io_print.rs:791`
  and its C twin, `src/runtime/runtime_native.c:28196`.
- The symbol tables of the seed: `common/src/runtime_symbols.rs:2465` and
  `compiler/src/codegen/runtime_sffi.rs:827`.
- `config/api/api_registry.sdn:3999` lists the symbol.
- `test/01_unit/runtime/c_runtime_unwrap_entrypoints_spec.spl:228` expects the C
  definition, and `test/01_unit/runtime/value_format_string_runtime_test.shs:16`
  calls it.
- The census of `scripts/check/check-rt-dual-implementation-ratchet.shs` counts
  the symbol; remove both twins in one commit.
- An older compiler can still emit a call to `rt_value_format_string`. Objects
  that it built need the symbol when they are linked again.

## i18n templates

    val x = 7
    val t = Greet_"n {x} w {x:5} f {x:.2f}"
    print("{t}")

prints `n {x} w {x:5} f {x:.2f}` on the seed before and after the change, on the
interpreter and the JIT, and gives no warning. The specs are text there too, but
so is the plain `{x}`: without arguments the template is not filled in at all.
The self-hosted rc.78 does not parse this form.
