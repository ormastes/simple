# Comment-only block body silently swallows the next statement (2026-10-04)

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.

**Severity:** P1 — silent miscompile, no diagnostic.
**Components:** pure-Simple parser `src/compiler/10.frontend/core/parser_stmts.spl`
`parse_block` (flat-body rule, lines ~391-398); Rust seed parser shows the same behavior.

## Rule

A block must contain at least one statement. A deliberate empty body is written
with `pass` (optional rationale: `pass("why")`) or `pass_todo` / `pass_do_nothing`
/ `pass_dn` (rationale required, `REQC001` otherwise). A body made only of
comments is not a body and must be a parse error. The seed may tolerate it; the
pure-Simple compiler must not.

## Repro

```simple
fn main() -> i64:
    if false:
        # nothing
    print "after-if"
    0
```

Expected: parse error (empty `if` body; use `pass`).
Actual (seed `simple run`, 2026-10-04, built from origin/main + #2459): no error and
**`after-if` is never printed** — the comment line produces no Indent, so the
next statement at the header's column is taken as the `if` body ("flat body").
With `if true:` it looks correct by accident.

Inconsistent across headers (same seed): comment-only `fn`, `for` and `class`
bodies are rejected (`expected Indent`), comment-only `if` is accepted.

## Pure-Simple logic

`parse_block` accepts a body on a later line at the SAME column as its header
when the next token can start a statement (`parse_block_flat_body_can_start`).
After a comment-only line the lexer emits no Indent, so a following sibling
statement satisfies that rule and is consumed as the body. The comment above the
rule says a header with no body "is a parse error", but a following sibling
statement defeats that check.

## Fix direction

Reject the flat body when the body line is at the header's own indentation (a
sibling, not a body), or track that the only lines between the header and the
next token were comments and require Indent then. Error text should say
`empty block: use pass("reason")`. Add a regression spec covering `if`, `elif`,
`else`, `while`, `for`, `match` arms, `fn`, `class`.

## Resolution (2026-11-02, lane a6dffc9c/p12-1)

Checked against current policy/design: still valid as written (parser behavior;
no policy item makes comment-only bodies legal). Fixed in the pure-Simple parser:
`parse_block_lexical_body` records the header Newline token's line and rejects
the flat body when the next token is more than one line below it (blank or
comment-only lines in between), reporting `expected Indent`. A flat body on the
immediately following line is unchanged. A repo scan of `src/` and `test/` found
no source relying on a gap flat body (only doc-string false positives).

Evidence (bin/simple run, SIMPLE_LIB=src): before, `if/while/for/else` with a
comment-only body followed by a sibling parsed with no error; after, all report
`expected Indent` while a real indented body and `pass` still parse clean.
Regression spec: `test/01_unit/compiler/parser/comment_only_block_body_spec.spl`
(the `bin/simple test` runner on the current binary fails with
`unknown extern function: rt_tuple_len`, so evidence was gathered with a driver
calling `parse_module`/`parser_has_errors`).

Rust seed (`parser_impl/core.rs` `parse_block_after_newline_allowing_empty`) is
left unchanged: the rule above allows the seed to tolerate it; not rebuilt here.

## Seed note (2026-11-02, lane a6dffc9c/p12-5)

Checked against current policy/design: still valid as written (seed parity with
PR #5893). The Rust seed had the same defect, confirmed red:
`if false:\n    # c\nprint(1)` parsed OK with `print(1)` as the `if` body.
Fixed in `src/compiler_rust/parser/src/parser_impl/core.rs`
`parse_block_after_newline_allowing_empty`: the flat body is taken only when
the first body token is on the line immediately after the header Newline;
otherwise it falls through to `expect(Indent)` ("expected indented block").
Gate: `src/compiler_rust/parser/tests/comment_only_block_gate.rs` (6 tests).
A scan of `src/compiler`, `src/lib`, `src/app` (14,991 .spl files) found no
gapped flat body. Four other parser test targets fail identically with and
without this change (error_recovery_test, expression_tests,
kernel_relocation_consumers_strict_parse, test_decorator_helpers): pre-existing.
