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

The `chars` method in the same file, which works, builds its elements with `"{ch}"`. Suspected, not proven: the text
that `to_text()` returns is freed after the call while the list still points to it. `"{ch}"` in `eval_for` is a
candidate fix. It needs a rebuilt Stage 2 to verify; the code is the same on `release/1.0.0` today.

## Fix (pending rebuilt Stage 2)

`src/compiler/10.frontend/desugar/collection_desugar.spl` Pattern F rewrites `for b in s.chars()` to `for b in s`,
which explains why both `for a in "gab"` and inline `for b in s.chars()` hit `eval_for` (`Value.String`) at
`interpreter_control.spl:1135`, while `val cs = s.chars(); for c in cs:` hits `case "chars"` at line 1554.
Line 1135 now uses `"{ch}"` to match `case "chars"`. Exact Stage-2 root cause and formal closure remain pending a
rebuilt Stage 2 binary running `test/01_unit/compiler/interpreter/for_in_text_elements_spec.spl`.

## Effect on other checks

A spec run with `<stage2> run` whose code walks over a text reports false failures. `native_tool_authority_spec` is one:
its digest check walks over the characters.

Reproducer: `test/01_unit/compiler/interpreter/for_in_text_elements_spec.spl`, first example, run with `<stage2> run`.
