# text.char_at(i): the engines disagree on the unit, and so do the documents

- Status: open, needs an owner decision. Severity: P1. Date: 2026-12-30.

## Symptom

`len()` counts characters. In native code `char_at(i)` takes byte `i`, so a loop
over `0..s.len()` with `s.char_at(i)` gives broken characters and misses the end
of any text that is not ASCII.

| Engine | `char_at(i)` counts |
| --- | --- |
| Seed interpreter, Rust runtime (JIT) | characters |
| Self-hosted native, hosted: `spl_str_slice(s, i, i + 1)` | bytes |
| C runtime `rt_string_char_at` and its Simple twin | bytes |
| Self-hosted interpreters (`interpreter_control.spl`, `access_literal_assign_eval.spl`) | bytes |

## What the documents say

- `doc/05_design/language/text/text_len_counts_characters_2026-11-07.md` lists
  `len()`, `s[i]`, `s[a:b]` as characters and `byte_len`, `byte_at`, `substring`,
  `slice`, `index_of` as bytes. It does not list `char_at`.
- The owner decision of 2026-11-13 in ADR-005 says that only `len()`, `s[i]` and
  `s[a:b]` count characters. That makes `char_at` count bytes.
- ADR-005 section 7 refers to
  `test/01_unit/language/text_char_primitive_engine_contract_spec.spl`, and the
  guide to `text_index_branches/text_index_codepoint_vs_byte_spec.spl`. Both
  expect characters: `"h\u{e9}llo".char_at(1) == "\u{e9}"`.
- `2026-08-01_interpreter_char_code_at_byte_indexed.md` says the self-hosted
  interpreters are byte-indexed on purpose and must not be changed on one side.

Nothing was changed. `s[i]` counts characters by every document.

## If characters are chosen

Lower `char_at(i)` to the character slice that `s[i:i + 1]` uses, with `""` for a
negative index, and change the C runtime, its twin and both self-hosted
interpreters in the same change. About 630 uses in `src` need a check, since some
pair `char_at` with a byte offset.
