# Pure-Simple Default-Trait `is_empty` Link Gap

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Status

Open compiler-owner defect with bounded source compatibility applied to the
three Stage-4 modules that blocked the SimpleOS memory-leveling build.

## Failure

The pure-Simple native pipeline can resolve built-in array or text
`is_empty()` calls to the default `Len.is_empty` or
`ExactSizeIterator.is_empty` trait symbol without emitting that default body.
Stage-4 then fails with an undefined reference.

## Compatibility

Affected built-in checks in the Lean backend, Lean MIR translator, and easy-fix
lint rules use the equivalent direct expression `len() == 0` (or `!= 0`). This
keeps native lowering on the existing tag-aware length path and does not alter
user-defined `is_empty` methods.

## Required Owner Fix

Native trait lowering must materialize reachable default method bodies or
rewrite a default call through the concrete receiver implementation. Once that
is verified for arrays, strings, Dicts, and custom trait implementors, these
compatibility expressions may return to the standard API spelling.

