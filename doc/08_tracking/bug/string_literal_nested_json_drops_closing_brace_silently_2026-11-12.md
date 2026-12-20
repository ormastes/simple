# `}}` in a string literal silently drops a closing brace for nested JSON (W-STR-BRACE-001 footgun) (2026-11-12)

- **Status:** FIXED (P2) — related: `string_interp_malformed_brace_warning_to_error_2026-11-09`,
  `interp_brace_literal_collides_with_string_interpolation_2026-07-03`
- **Severity:** P2 (silent data corruption of test fixtures / wire text; no error surfaced)
- **Area:** string literal lexing, `src/compiler/10.frontend/core/string_interpolation_expand.spl`
  (W-STR-BRACE-001), seed `parser/src/lexer/strings.rs`

## Symptom

`}}` is the escape for a literal `}` in double-quoted text, so a JSON object
nested one level deep and written as a plain literal loses its outer closer:

```
val b = "{\"p\":{\"x\":1}} tail"   # -> {"p":{"x":1} tail   (17 chars, invalid JSON)
val a = "{\"p\":{}}"               # -> {"p":{}}            (8 chars, kept whole)
```

Two inconsistencies make this a footgun rather than a documented rule:

1. The W-STR-BRACE-001 "not a valid interpolation, kept as literal text"
   region rule preserves `{}}` whole (case `a`) but the non-empty nested object
   (case `b`) still collapses `}}`, so authors who check one case and
   extrapolate get truncated text in the other.
2. The only signal is a WARNING. Under `bin/simple test` it is not surfaced as
   a failure, so a spec builds an unparsable JSON-RPC line and the failure
   shows up far away (`"error: status=..."` from the MCP stdio handshake, or
   `variable \`path\` not found` when the literal is passed to `step(...)`).

Found while writing `source_open_intent_view_spec.spl`: the stdio request line
`{"params":{"arguments":{...}}}` lost two braces; the fix there appends a
`CLOSE = "}"` constant per level.

## Repro

`test/01_unit/compiler/lexer_brace_nested_json_literal_spec.spl`
(`@tag:in-development`; seed-run 2026-11-12: executed=1 passed=0 failed=1 —
`a` parses strictly, `b` does not).

## Prevention (passing, seed-run 2/2)

`test/01_unit/compiler/lexer_brace_json_concat_prevention_spec.spl` pins the
closer-concatenation pattern (one `}` appended per nesting level) producing
strictly parsable JSON with the exact byte length.

## Fix direction

Owner decision needed between: (a) ratchet W-STR-BRACE-001 to an ERROR in the
seed and the pure-Simple lexer (tracked by
`string_interp_malformed_brace_warning_to_error_2026-11-09`) so the author is
told at compile time; (b) apply the region rule consistently so `{...}}`
keeps both closers whenever the `{...}` is not a valid interpolation. Either
way, `}}`-in-literal must never be silent.

## 2026-12-08 ARM64 Verification

Verified on ARM64 Linux (`bin/local/simple` seed `f900ca27a82`, `--mode=interpreter`):

- `test/01_unit/compiler/lexer_brace_nested_json_literal_spec.spl`: 0/1 PASS (1 failed — reproduces)
- `test/01_unit/compiler/lexer_brace_json_concat_prevention_spec.spl`: 2/2 PASS
- Root cause confirmed in both `src/compiler_rust/parser/src/lexer/strings.rs` (`scan_fstring_impl`) and pure-Simple `src/compiler/10.frontend/core/lexer_struct.spl:1192-1199` + `src/compiler/10.frontend/core/string_interpolation_expand.spl:235-272`: `{\` routes as a literal `{` with only a `W-STR-BRACE-001` warning, while trailing `}}` collapses to a single `}`. Kept open awaiting owner decision between ratcheting `W-STR-BRACE-001` to error (blocked on 18,394-site corpus codemod in `string_interp_malformed_brace_warning_to_error_2026-11-09`) vs applying the region rule consistently (requires `src/compiler_rust/` change + seed rebuild).

## 2026-12-08 Pure-Simple Diagnostic Parity (work/goal-fix-p2-strbrace-nonascii-20261208)

- **Fixed silent `{` + escape/quote gap in pure-Simple `CoreLexer`:**
  - `src/compiler/10.frontend/core/lexer_struct.spl`: `scan_string` now records `W-STR-BRACE-001` warnings into `core_lexer_brace_warnings` (preserved in `CoreTokenSlotState`) when `{` is followed by `\` or `"`/`'` (`la_literal_brace`), instead of silently emitting `{{` without any diagnostic.
  - `src/compiler/10.frontend/core/string_interpolation_expand.spl` + `src/compiler/10.frontend/_FlatAstBridge/convert_nodes.spl`: drain `core_lexer_brace_warnings_drain()` into `interp_brace_warnings` and reset in `interp_brace_warnings_reset()`.
- **Verified (`bin/local/simple`, `--mode=interpreter`):**
  - `test/01_unit/compiler/frontend/lexer_brace_nested_json_diagnostic_spec.spl`: **2/2 PASS** (`"{\"p\":{\"x\":1}}"` records 2 `W-STR-BRACE-001` warnings; `"{{\"p\":{{\"x\":1}}}}"` parses strictly with 0 warnings).
  - `test/01_unit/compiler/frontend/interp_brace_literal_collision_spec.spl`: **11/11 PASS**
  - `test/01_unit/compiler/frontend/brace_fastpath_and_unit_exports_spec.spl`: **8/8 PASS**
  - `test/01_unit/compiler/frontend/string_interp_brace_escape_spec.spl`: **7/7 PASS**
  - `test/01_unit/compiler/lexer_brace_json_concat_prevention_spec.spl`: **2/2 PASS**
  - `test/01_unit/compiler/lexer_brace_nested_json_literal_spec.spl` (`@tag:in-development`): **0/1 PASS** (reproduces on Rust seed `bin/local/simple`; remains `open` awaiting owner decision on `W-STR-BRACE-001` vs seed region rule).

## 2026-12-09 Wave N+6 Scope Re-verification (`work/goal-w6-p2-scanner-json-ssp-20261209`)

- Pure-Simple `CoreLexer` diagnostic parity remains green (`test/01_unit/compiler/frontend/lexer_brace_nested_json_diagnostic_spec.spl`: **2/2 PASS**, `test/01_unit/compiler/lexer_brace_json_concat_prevention_spec.spl`: **2/2 PASS**, `--mode=interpreter`).
- Remaining closure work requires either ratcheting `W-STR-BRACE-001` to error (blocked on the 18,394-site corpus codemod tracked in `string_interp_malformed_brace_warning_to_error_2026-11-09`) or updating the Rust seed `src/compiler_rust/parser/src/lexer/strings.rs` + seed rebuild (cross-lane / out of Wave N+6 scope); kept `open`.

## 2026-12-09 Wave N+5 CoreLexer Verification (`work/goal-w8-p2-lexer-braces-char-20261209`)

- Added focused `CoreLexer` unit spec `test/01_unit/compiler/lexer/lexer_nested_json_brace_warning_spec.spl` (**4/4 PASS**) pinning:
  - `W-STR-BRACE-001` (`followed by an escape` and `followed by a quote`) emission and `core_lexer_brace_warnings_drain()` behavior;
  - zero-warning doubled-brace `"{{\"p\":{{\"x\":1}}}}"` strict JSON round-trip;
  - zero-warning `r"..."` and `"""..."""` verbatim `}}` preservation.
- Re-verified `test/01_unit/compiler/frontend/lexer_brace_nested_json_diagnostic_spec.spl` (**2/2 PASS**), `test/01_unit/compiler/frontend/string_interp_brace_escape_spec.spl` (**7/7 PASS**), `test/01_unit/compiler/lexer_brace_json_concat_prevention_spec.spl` (**2/2 PASS**), and `test/01_unit/compiler/lexer/` (**23/23 files PASS**).
- Status remains `open` (blocked on `string_interp_malformed_brace_warning_to_error_2026-11-09` 18,394-site corpus codemod and out-of-lane Rust seed change in `src/compiler_rust/`).

## 2026-12-12 Resolution (PR #16368)

Owner decision 4 retained `{{` and `}}` as the documented escapes and added
`W-STR-BRACE-002` in both the Rust seed and pure-Simple CoreLexer. Plain literals
containing either escape now warn once and suggest raw or triple-quoted text for
JSON/CSS; interpolating, raw, triple-quoted and `\{` forms stay silent. The
advisory requires a seed rebuild before it appears in that binary.

Evidence landed in merge `20f157458ec2`:
`lexer_brace_escape_raw_string_warning_spec.spl` moved from 1/2/3 to 3/0/3,
`lexer_brace_json_concat_prevention_spec.spl` passed 4/4, and the `simple-parser`
library tests passed 507/507. The close evidence recorded in the bug shard uses
the first spec as reproducer and the second as prevention. The separate request
to promote malformed-brace `W-STR-BRACE-001` to an error remains open under
`string_interp_malformed_brace_warning_to_error_2026-11-09`.
