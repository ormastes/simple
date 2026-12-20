# seed leaves an interpolation holding an escaped quote followed by a colon as literal text

Status: FIXED (P2), 2026-12-13
Date: 2026-12-12

## Symptom

The Rust seed does not evaluate this interpolation. The text stays literal:

```
"{x.contains("a\":1")}"
```

Expected: the call result. The trigger is an escaped quote followed by a colon
inside a nested string literal inside `{...}`.

## Evidence

Reported by the 2026-12-12 release/1.0.0 sweep. Not re-run when this record was
filed; no reproducer spec yet. Related, not the same record:
`fstring_nested_quoted_literal_in_interpolation_misparsed_2026-08-17.md`.

## 2026-12-13 · Parser library regression

The original expression produced an unexpected right parenthesis on this
release. The outer lexer consumed the escape and closed the inner argument
too early. The lexer now forwards escape pairs in directly quoted arguments
to the inner lexer. Delimiters escaped at the outer level keep their own
decoding pass.

The parser integration test checks the actual method and decoded argument
for a colon, closing brace, trailing backslash and escaped delimiters. The
unit spec parses successfully. Its runtime assertions still require a
self-hosted CLI.
