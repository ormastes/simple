# `s{...}` set literal is unparsed — seed has no production, self-hosted frontend has half
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-09-06
**Status:** CLOSED 2026-12-06 (lane p3-k1) — feature landed 2026-11-09 in both parsers (see lane p3-k2 addendum below); verified on the deployed Windows seed `simple-local-20261202-carbon.exe`: `test/03_system/feature/usage/set_literal_spec.spl` 13/13 (`outcome=OK`), and a bare `s{1, 2, 3}` probe parses and runs (rc=0). Residual JIT no-import resolution gap filed as `jit_set_literal_global_load_unresolved_2026-12-06.md`.
**Severity:** P3 — the set TYPE and all its OPERATIONS now work; only the literal
sugar is missing, and `Set.from([...])` is a complete substitute.

## Symptom

`s{1, 2, 3}` does not parse on the deployed compiler:

```
$ bin/simple run /tmp/p1.spl        # fn main(): val nums = s{1, 2, 3}
error: compile failed: parse: in "/tmp/p1.spl":
       Unexpected token: expected expression, found Comma
```

The error is misleading: `s{` is not recognised as a literal prefix, so `s`
lexes as an identifier and `{1` opens a block; the first `,` is then
unexpected. Nothing reports "set literal unsupported".

## Where the feature actually stands

This is not a greenfield gap — it is a half-built feature whose two halves are
in different compilers.

**Rust seed (`src/compiler_rust`) — the DEPLOYED binary, nothing at all:**
`grep -rn "SetLit" src/compiler_rust --include=*.rs` returns **0 hits**. No
token, no AST node, no production.

**Pure-Simple compiler (`src/compiler/**.spl`) — everything DOWNSTREAM exists,
nothing upstream:**

| Layer | File | State |
|---|---|---|
| AST node | `10.frontend/parser_types_expr.spl:426` | `SetLit([Expr])` declared |
| Token | `10.frontend/lexer_types.spl:190` | `SetLitStart` declared |
| HIR node | `20.hir/hir_definitions.spl:580` | `SetLit(elements, elem_type)` |
| HIR lowering | `20.hir/hir_lowering/_Expressions/expression_core.spl:352` | implemented |
| Type inference | `30.types/type_infer/inference_expr.spl:448` | implemented |
| MIR lowering | `50.mir/_MirLoweringExpr/literals.spl:600` | implemented |
| Config | `src/lib/nogc_sync_mut/src/config.spl:158-166` | `default_set()`, `prefix: "s"` |
| **Parser production** | — | **MISSING — nobody constructs `ExprKind.SetLit`** |
| **Lexer production** | — | **MISSING — nobody emits `SetLitStart`** |

`SetLitStart` sits in `10.frontend/lexer_types.spl`, which is **not** the live
lexer. The live path is
`frontend.spl:94 parse_full_frontend_with_scope` → `flat_ast_bridge` →
`core/lexer.spl` + `core/parser.spl` (flat pool, integer tags) →
`_FlatAstBridge/convert_nodes.spl`. `core/lexer_types.spl` has no `SetLitStart`,
and there is no `EXPR_SET_LIT` flat-pool tag anywhere
(`grep -rn EXPR_SET_LIT src/compiler` → 0 hits).

## Why it was not implemented in this lane

Implementing it in the pure-Simple frontend would resolve **zero** observable
TODOs: `bin/simple test` runs the Rust seed, so a self-hosted-only production
cannot be reached from any spec until a bootstrap redeploys. The work is also
wide for a P3 sugar — a new `core/lexer_types.spl` token, a `core/lexer.spl`
adjacency rule, a core-parser production, a new `EXPR_SET_LIT` flat tag, the
converter arm in `convert_nodes.spl`, the four tag-walks in
`desugar/placeholder_lambda.spl` (191/490/641/806) and the dispatch in
`70.backend/backend/compile_c_entry.spl:145` — six-plus shared-frontend files.

## Unblock condition

Either lane resolves it; the seed lane is the one that makes it observable.

1. **Seed lane (makes `s{}` usable):** add the `s` + adjacent `{` prefix rule to
   the seed lexer and a set-literal production to the seed parser, rebuild, and
   redeploy `bin/release/<triple>/simple`.
2. **Self-hosted lane (needed for bootstrap parity):** the six-plus files above.

No collision risk was found for the `s` + `{` adjacency rule: across `src/` and
`test/`, every non-comment `s{` occurrence is inside a string literal
(`src/lib/scv/event_source.spl:22`, `nogc_async_mut/mcp/diag_edit_tools.spl:233`),
where the lexer is already in string context.

## Related

- `test/03_system/feature/usage/set_literal_spec.spl` — the set TYPE and all five
  operators are now exercised against the real `Set<T>` (13/13). The inline
  `# val nums = s{1, 2, 3}  # TODO: Set literal syntax not yet implemented`
  comments are deliberately retained and remain accurate.
- `test/03_system/feature/usage/custom_literal_spec.spl` — sibling spec, still on
  its own local text-matching harness (`is_custom_set_literal` compares
  `starts_with("s{")`). Next candidate once the literal lands.
- `src/lib/nogc_sync_mut/src/set.spl` — `Set<T>` was unusable until 2026-09-06;
  its `Map<T, bool>` index needed `T: Hash` and `Map` aborts on `i64` keys.
  Membership is now an O(n) scan of `items`. Restoring a hash index depends on
  fixing `Map` for primitive keys, which is a separate open item.


## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with the recorded status: OPEN feature gap — seed has no s{...} production and the self-hosted frontend has half. Implementing the set-literal grammar end-to-end (lexer + both parsers + literal lowering) exceeds the per-bug timebox and needs grammar-owner sign-off. No in-lane change.

---

## Lane disposition 2026-11-13 (live-p3-l4, work/live-p3-l4-20261113, base f790f7f266e)

Concurs with p3-comp1: still an OPEN feature gap — the Rust seed has no `SetLit` token/AST/production (`grep SetLit src/compiler_rust` = 0), and the pure-Simple frontend still has everything downstream of the parser with the lexer/parser productions missing (no `EXPR_SET_LIT` flat tag anywhere in `src/compiler`). Implementing it end-to-end is the six-plus shared-frontend-file change the record lists, needs grammar-owner sign-off, and is unobservable from any spec until a seed rebuild redeploys — seed-lane work first per the record's own unblock ordering. `Set.from([...])` remains the complete substitute; the type and all five operators stay exercised (13/13 in `test/03_system/feature/usage/set_literal_spec.spl`). No in-lane change. Owner: seed grammar lane, then self-hosted frontend lane.

## Addendum 2026-12-06 (lane p3-k2) — blocking claim outdated: implemented in both parsers

The body above is no longer accurate at `origin/release/1.0.0`
(`c8f2ea06adc`). The owner decision this doc was waiting for was made
2026-11-09, and the feature landed the same day in BOTH compilers as parse-time
lowering to `Set.from([a, b, c])` — no new AST/HIR/MIR nodes by design:

- Seed: `TokenKind::SetLitStart` (`parser/src/lexer/identifiers.rs:60`),
  production `parse_set_literal`
  (`parser/src/expressions/primary/collections.rs:215`), lexer test
  (`lexer_tests_syntax.rs:227`); commits `718204635d5` + `91931d0a424`
  (2026-11-09).
- Self-hosted: `TOK_SET_LIT_START` production building the identical
  `Set.from` shape (`10.frontend/core/_ParserPrimary/primary_expr.spl:1110`,
  `core/lexer_struct.spl:1444`, `core/lexer_types.spl:153`).

The recorded "grep `SetLit` in `src/compiler_rust` = 0 hits" and
"parser/lexer productions MISSING" statements are therefore wrong at tip. What
may still be true: a deployed `bin/simple` older than the 2026-11-09 seed
would still reject `s{...}`. Next action: run a 3-line `s{1, 2, 3}` probe on
the current deployed binary; if it parses, close this doc and refresh the two
linked specs' retained TODO comments. No scope decision remains — the 1.0
answer was the 2026-11-09 owner decision.
