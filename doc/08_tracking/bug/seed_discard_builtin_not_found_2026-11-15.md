# Seed rejects `discard` (function discard not found)

Status: implemented (verification pending)
Found: 2026-11-15, REV-01 (PR #9449)

## Symptom
On the Rust seed (`seed-attr2/simple.exe`), a spec statement `discard <expr>`
fails with `function discard not found`.

## Workaround (tagged)
`test/01_unit/lib/scv/rev01_pinned_revision_lease_spec.spl` uses
`val _ignored = <expr>` instead of `discard <expr>`. Revert to `discard` once
the seed supports it.

## Resolution (2026-12-11, Lane 7)
Both the Rust seed and the pure-Simple parser now accept statement-leading
`discard <expr>` and `discard(<expr>)` as soft keywords, desugaring to the
existing `_ = <expr>` wildcard assignment (evaluate the RHS once for its
effects, produce a unit-valued block). Assignments (`discard = 1`,
`discard := 1`), member/index uses (`discard.f()`, `discard[0]`), and
expression-position calls (`val y = discard(2)`) keep ordinary identifier
semantics.

- Rust seed: `src/compiler_rust/parser/src/expressions/no_paren.rs` (+ unit
  tests in `src/compiler_rust/parser/src/discard_statement_test.rs`).
- Pure-Simple: `src/compiler/10.frontend/core/parser_stmts.spl`
  (`parser_stmt_discard_ahead`).
- Reverted the tagged workaround in
  `test/01_unit/lib/scv/rev01_pinned_revision_lease_spec.spl`.
- Regression spec:
  `test/01_unit/compiler/driver/seed_discard_statement_spec.spl` with fixture
  `test/fixtures/seed_discard_statement/main.spl` (strict JIT + interpreter +
  pure-Simple HIR + must_use).
