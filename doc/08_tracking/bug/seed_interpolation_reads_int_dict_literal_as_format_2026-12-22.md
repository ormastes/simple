# The seed reads `"{1: 10}"` as a format width, the self-hosted compiler as text

**Status:** verification pending (P3), fixed in the seed source on 2026-12-23 (3980b941a28); a debug seed built on 2026-12-23 prints `[{1: 10}]` on the interpreter, the JIT and from `compile --native`; `native-build` and the llvm backend not run
**Date:** 2026-12-22

`print "[{1: 10}]"` prints `[1         ]` (the value 1 in width 10) on every seed lane. rc.78 prints `[{1: 10}]`
with `run`, `compile` and `native-build`. `"{1: 10, 2: 20}"`, `"{\"x\": 10}"` and `"{{1: 10}}"` agree everywhere.

The seed splits at the colon when the right side looks like a format spec (`is_format_spec` in
`src/compiler_rust/parser/src/lexer/strings.rs`). It has done so since at least April 2026.

This broke four fixtures of `collection_literal_membership_spec`: the compiler was given `1         ` followed by `.contains_key(key)`.
They now write `{{1: 10}}`, which both compilers read as a dict literal. The text reading is right (decision 2026-12-23): the seed no longer applies Python-style specs.
