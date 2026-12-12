# seed leaves an interpolation holding an escaped quote followed by a colon as literal text

Status: OPEN (P2)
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
