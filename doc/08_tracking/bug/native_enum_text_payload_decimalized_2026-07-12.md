# Native enum text payload becomes a decimal pointer

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status (2026-07-15):** Pure-Simple enum payload typing fix landed. Strict
default-LLVM + explicit-Cranelift callback/match/field-assignment regression added to
`scripts/check/check-native-seed-parity.shs`; execution awaits a fresh
pure-Simple compiler binary.

## Symptom

In the compiled UI access checker, `UIEvent.Action(name: "run")` reaches
`UISession.dispatch` with a value that serializes as a decimal pointer (for
example `679740705`) instead of `run`. Interpreter-focused tests hang and do
not provide contrary evidence.

## Reproducer

Build `scripts/check/check-ui-cli-access.spl` with the canonical Cranelift
entry-closure command recorded in `.spipe/ui-cli-llm-access/state.md`, then run:

```sh
build/bootstrap/ui-cli-access-link-root-20260712/check-ui-cli-access-final --scenario live-tui-loop
```

The retained snapshot contains an `action` event whose payload is numeric,
while the adjacent request/result events retain their text correctly.

## Expected

Text stored in an enum variant must remain tagged text across construction,
callback delivery, pattern binding, and assignment to another text field.

## Owner and constraints

Owner: native enum construction/pattern-binding lowering. Fix once in the
compiler; do not add UI-local pointer formatting, runtime aliases, or fake
history events. Add a minimal native regression that constructs a text-bearing
enum, passes it through a callback, pattern-matches it, and asserts the text.


## Triage 2026-11-25 (work/p2w4-af-20261125)

The "Open 2026-09-16 — needs owner triage" header is stale bookkeeping: the
2026-07-15 status above records the pure-Simple enum payload typing fix as
landed with a strict dual-backend regression added. Confirmed at
`origin/release/1.0.0` that the regression case exists:
`scripts/check/check-native-seed-parity.shs:2271` runs
`enum_text_callback` expecting `run` (the exact payload this bug
decimalized), with the case writer at line 1223.

Execution of that parity case requires a fresh pure-Simple self-hosted
compiler binary; this session's only binary is the pinned Rust seed
v1.0.0-rc.1 (`bin/simple.exe`), which is bootstrap-only and additionally
cannot run `bin/simple.exe test` at this tip (rejects the
`@representation_boundary` decorator used by `src/app/test_runner_new`).
Status unchanged: fix landed, native execution verification pending a
self-hosted binary. Not independently re-verified here.
