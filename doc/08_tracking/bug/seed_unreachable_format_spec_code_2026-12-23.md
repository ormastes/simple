# Rust seed: the code that formats a value by a spec is unreachable

- **Date:** 2026-12-23
- **Status:** closed (2026-12-30, linux-x86_64: blk_format_spec_tests verified 51/51 lib filtered + 51/51 interpreter_flattened_module_globals + 14/14 and 3/3 format specs; runtime symbol kept for older objects, see below)
- **Severity:** P3
- **Component:** Rust seed (parser, HIR, MIR, code generation, runtime) and the C runtime

The seed keeps `{x:.2f}` and the other Python-style specs as text
(`python_style_format_specs_literal_on_self_hosted_2026-12-23`).

## State after the removal of 2026-12-23 (boot-seed-s1)

The first form of this record said that the lexer never makes an
`ExprWithFormat` token. That was wrong. There are three things with this name:

- `FStringToken::ExprWithFormat` (lexer, `parser/src/lexer/strings.rs`) is made
  for every `{a:b}` whose right side looks like a spec. The parser needs it to
  keep the text and to choose the warning. **Kept.**
- `FStringPart::ExprWithFormat` of the AST had one construction from source,
  in `parser/src/expressions/primary/i18n.rs`, for a token that the i18n lexer
  never makes. **Removed**, with every arm that matched it, the HIR lowering to
  `rt_value_format_string`, and the interpreter's `format_value_with_spec_interp`.
- `FStringPart::ExprWithFormat` of the MIR was never constructed. **Removed**,
  with its Cranelift and LLVM arms and the mirror in
  `lib/std/src/tooling/compiler/mir_types.spl`.

## What is left, and why

- `rt_value_format_string` in both runtimes
  (`src/compiler_rust/runtime/src/value/sffi/io_print.rs`,
  `src/runtime/runtime_native.c`), the symbol tables
  (`common/src/runtime_symbols.rs`, `compiler/src/codegen/runtime_sffi.rs`,
  `compiler/src/interpreter_extern/jit_sandbox_native.rs`),
  `config/api/api_registry.sdn`, the simple-os stubs and the two tests that pin
  the C definition. An object built by an older compiler can still call the
  symbol, so its removal is a decision about the runtime ABI, not dead code.
- The seed's MIR rules keyed on the name `rt_value_format_string`
  (`mir/lower/array_move.rs`, `mir/lower/lowering_expr_builtin.rs`,
  `codegen/instr/calls.rs`, `codegen/common_backend.rs`) and their unit tests.
  No seed lowering emits that call any more. They are text-ownership rules of
  the JIT and were left to the lane that owns those files.

## i18n templates

    val x = 7
    val t = Greet_"n {x} w {x:5} f {x:.2f}"
    print("{t}")

prints `n {x} w {x:5} f {x:.2f}` on the seed before and after the change, on the
interpreter and the JIT, and gives no warning (run again after the removal: same text). The specs are text there too, but
so is the plain `{x}`: without arguments the template is not filled in at all.
The self-hosted rc.78 does not parse this form.
