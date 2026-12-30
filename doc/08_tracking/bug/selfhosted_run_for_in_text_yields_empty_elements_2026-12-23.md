# `for ch in text` gives empty texts in `run` of the self-hosted compiler

- **Status:** VERIFICATION PENDING
- **Severity:** P1 (silent wrong values)
- **Found:** 2026-12-23 on linux aarch64, Stage 2 `12300caf1aed` (source `eefba6a212f`), command `run`

## What happens

    fn main():
        for a in "gab": print "[{a}] {a.len()}"

prints `[] 0` three times. The number of rounds is right, each element is empty. `for b in s.chars()` written
directly in the loop head gives the same. These are right in the same program: `val cs = s.chars()` and then
`for c in cs`, and a loop over `s.split(",")`. Programs compiled by the same binary (Cranelift and LLVM) and the
interpreter of the Rust seed are right too.

## Where

`eval_for` in `src/compiler/70.backend/backend/interpreter_control.spl`, case `Value.String`:

    for ch in s.chars():
        items = items.push(backend_value_string_v1(ch.to_text()))

The `chars` method in the same file, which works, builds its elements with `"{ch}"`.
Cause, read in the machine code of two Stage 2 binaries: `ch.to_text()` calls `type__to_text` from
`src/compiler/30.types/_TypeLayout/layout_core.spl`. That function names a `HirType` and returns `""` for anything else.
The seed's file-by-file build filed it as `to_text`, the part after the last `__`
(`native_file_by_file_build_binds_erased_method_by_name_2026-12-23`). No text is freed. Three other functions had the
same wrong call: `hosted_nm_address`, `parser_collection_normalize_declaration` and `_strip_sdn_comment`. The function is
now called `layout_type_name`, which removes all four in the next Stage 2.

## Fix (pending rebuilt Stage 2)

`src/compiler/10.frontend/desugar/collection_desugar.spl` Pattern F rewrites `for b in s.chars()` to `for b in s`,
which explains why both `for a in "gab"` and inline `for b in s.chars()` hit `eval_for` (`Value.String`) at
`interpreter_control.spl:1135`, while `val cs = s.chars(); for c in cs:` hits `case "chars"` at line 1554.
Line 1135 now uses `"{ch}"` to match `case "chars"`. Closing the row needs a rebuilt Stage 2 that runs `test/01_unit/compiler/interpreter/for_in_text_elements_spec.spl`.

## Effect on other checks

A spec run with `<stage2> run` whose code walks over a text reports false failures. `native_tool_authority_spec` is one:
its digest check walks over the characters.

Reproducer: `test/01_unit/compiler/interpreter/for_in_text_elements_spec.spl`, first example, run with `<stage2> run`.
