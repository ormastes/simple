# Leading-operator line continuation at the SAME indent does not parse
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-08-17
**Status: fixed
See "Why the obvious fix is wrong" below. Reproduced again 2026-08-17; reproduced once more on the fresh seed (build 46fe8f6b6def) by lane compiler6 on 2026-11-11.
**Severity:** MEDIUM — `src/lib/nogc_async_mut/wm/wm_optimization.spl` (and every
module importing it) fails to parse
**Found by:** `src/lib/**` parse sweep (7780 files)
**Binary:** `/mnt/data/cgtw2/release/simple` (freshly built Rust seed) — also
fails on the stale deployed binary, so this is not a fresh-build regression

## Relationship to the existing record

`doc/08_tracking/bug/parser_leading_operator_line_continuation_2026-08-01.md` is
marked FIXED and its repro genuinely passes today. That fix covered the
continuation line being **more indented** than the first line. The **same-indent**
shape was never covered and still fails.

## Minimal reproduction

FAILS — continuation at the same indent as the head line:

```simple
fn a1(a: text) -> text:
    "x" + a
    + "y"
```

```
error: compile failed: parse: Unexpected token: expected expression, found Plus
```

PASSES — identical expression, continuation indented one level deeper:

```simple
fn a2(a: text) -> text:
    "x" + a
        + "y"
```

## Real-world site

`src/lib/nogc_async_mut/wm/wm_optimization.spl:55-61`:

```simple
fn dirty_rect_info(r: DirtyRect) -> text:
    "DirtyRect(sid=" + r.surface_id.to_text()
    + " x=" + r.x.to_text()
    + " y=" + r.y.to_text()
    ...
```

## Expected

A line beginning with a binary operator continues the previous expression
regardless of its indent — a line cannot start with an infix operator otherwise,
so there is no ambiguity to resolve.

## Re-verified 2026-08-17 (still fails)

Binary: `/mnt/data/worktrees/simple-main/bin/release/x86_64-unknown-linux-gnu/simple`,
size 59537240, mtime 2026-08-17 12:58:51 UTC.

```
$ cat r2.spl
fn a1(a: text) -> text:
    "x" + a
    + "y"
fn main() -> i64:
    print("{a1("q")}\n")
    0
$ bin/simple run r2.spl
[INFO] JIT compilation failed, falling back to interpreter: module load error: parse: in ".../r2.spl": Unexpected token: expected expression, found Plus
error: compile failed: parse: in ".../r2.spl": Unexpected token: expected expression, found Plus
```

## Root cause located (pure-Simple frontend), file:line

`src/compiler/10.frontend/core/lexer_struct.spl:325-332`, `fn leading_op_continues`:

```simple
fn leading_op_continues(indent_level: i64, p: i64) -> bool:
    if not token_can_end_expr(self.cur_kind):        # guard 1
        return false
    val stack_len: i64 = self.indent_stack.len()
    val current_indent: i64 = self.indent_stack[stack_len - 1]
    if indent_level <= current_indent:               # guard 2  <-- THIS
        return false
    self.line_starts_binary_op(p)
```

Guard 2 is the exclusion. `indent_level == current_indent` is the same-indent
case and is rejected by the `<=`. Call sites: `lexer_struct.spl:1252-1256`
(Indent suppression) and `:1367-1372` (Newline suppression). The operator
recogniser is `line_starts_binary_op` at `:282`. Rust seed counterpart of the
whole mechanism is the trailing/leading continuation logic in
`src/compiler_rust/parser/src/`; the `expected expression, found Plus`
diagnostic text is the seed's (`parser/src/error.rs`).

## Why the obvious fix is wrong — DO NOT relax `<=` to `<`

The one-character change `if indent_level < current_indent` is what this row's
"Expected" section implies, and it **silently miscompiles real in-tree code.**

This row asserts "a line cannot start with an infix operator otherwise, so there
is no ambiguity to resolve." That is **false for `+` and `-`, which are also
unary**, and the ambiguity is live, not theoretical.

Counter-example, real code, found by scanning `src/**` and `test/**` for a line
starting with a binary operator at the SAME indent as the line above it —
`src/compiler/85.mdsoc/cross_query.spl:128-137`:

```simple
    if ch == "1": return 1
    ...
    if ch == "9": return 9
    -1
```

The trailing `-1` is an **implicit return** at the same indent as the statement
above it. Guard 1 does not save it: the previous token is the integer literal
`9`, which `token_can_end_expr` accepts. So with `<=` relaxed to `<`, the lexer
folds the lines into `return 9 - 1` and the function returns **8 instead of -1**
— a wrong answer with no diagnostic, in the MDSOC layer-number parser.

This is the same hazard class the guard was added for. Note that the existing
regression spec
`test/01_unit/compiler/parser_leading_operator_continuation_spec.spl` documents
negative shape #2 as an implicit return that **DEDENTS** out of a loop body
(`indent_level < current_indent`), which a `<`-relaxation preserves — so that
spec would stay GREEN while `cross_query.spl` silently broke. **The existing
test suite does not cover this hazard and would not catch the regression.**

Scan method (naive, counts docstring bullet lines too, so treat the totals as an
upper bound — the `cross_query.spl:137` hit was confirmed by reading the source):
walk `src/compiler src/lib src/app src/runtime test` for `.spl` lines whose first
non-space characters form a binary operator and whose indent equals the previous
non-blank non-comment line's indent. Ambiguous `+`/`-`-led hits dominate the
result set, which is why `+`/`-` cannot simply be waved through.

## What a real fix has to do

The defect is real and should still be fixed, but it needs a disambiguation
rule, not a relaxed comparison. Options, none implemented or measured here:

1. **Split the operator set by arity at same indent.** Permit the same-indent
   continuation only for operators that can never be unary (`*`, `/`, `%`, `<`,
   `>`, `&`, `^`, `==`, `!=`, `??`, `and`, `or`, `in`, `is`, `as`) and keep
   rejecting `+`/`-` there. Cheap and safe, but **does not fix this row's own
   repro or its real-world site** — `wm_optimization.spl:55-61` is `+`-led — so
   it is a partial fix at best.
2. **Use "is this the last statement of the block" (implicit-return position).**
   That is the actual discriminator, but it is not available in the lexer, which
   is where `leading_op_continues` lives. It would need the decision moved to
   the parser or a lookahead to the block's Dedent.
3. **Require the head line to be syntactically incomplete.** Also a parser-level
   property, not a lexer-level one.

Whoever takes this should decide between (2)/(3) and a grammar change, and must
add `cross_query.spl:137`'s shape to
`parser_leading_operator_continuation_spec.spl` as negative coverage FIRST —
the current spec does not contain it.

**No fix was applied for this row.** The `<=` at `lexer_struct.spl:330` is
unchanged, deliberately, on the evidence above.

## Not worked around

The source was deliberately left unchanged: reindenting it would erase the
repro and paper over a parser defect. Fix belongs in the frontend's
continuation handling.


## Verdict addendum 2026-11-11 — lane compiler6 (BLOCKED, OPEN kept)

Reproduced on the tracked fresh seed (`bin/simple.exe`, build 46fe8f6b6def,
seed-smoke): the minimal same-indent `+ "y"` repro still fails with
`Unexpected token: expected expression, found Plus`. The defect is LIVE.

Why this lane routes it BLOCKED instead of fixing:

1. The Rust seed parser now rejects same-indent `+`/`-`/`*` **by design**, with
   the exact hazard this record documents cited as the rationale:
   `src/compiler_rust/parser/src/expressions/binary.rs:458-466` — additive
   ops are parsed `indent_required` because a same-indent `-1` line after
   `return 15` is a new statement ("gluing it produced `return (15 - 1)` == 14").
   `*` is treated the same (`848b823cdf41`); `/` and `%` keep same-indent
   continuation (`binary.rs:487-525`) because they cannot begin a statement.
2. The record itself demands a disambiguation rule, not a relaxed comparison —
   its options (2) "last statement of the block" and (3) "head line
   syntactically incomplete" are both contradicted by the record's own repro
   (`"x" + a` is a complete expression and the `+ "y"` chain sits in
   implicit-return position in the real-world site), so choosing the rule is a
   **grammar-design decision for the language owner**, not a lane call.
3. Landing any such rule requires changing the Rust seed parser **and** the
   pure-Simple frontend together (the family spec tracks
   "Self-hosted frontend parity"), then rebuilding the seed. This lane is
   forbidden cargo/rustc and the tracked seed binary is the only executable
   frontend in the worktree, so a seed-side parser change is unlandable and
   unverifiable here.
4. Related untracked observation for the owner (not fixed here, unverifiable
   without a self-hosted binary): the pure-Simple front end
   (`src/compiler/10.frontend/core/lexer_struct.spl:358`,
   `leading_op_continues` guard 2) rejects same-indent continuation for ALL
   operators including `/` and `%`, while the seed accepts same-indent `/` and
   `%` — a divergence in the safe direction only.

Exact grant needed to unblock: (a) language-owner decision on the
same-indent `+`/`-` disambiguation rule (or WONTFIX with the seed's current
design documented as the resolution); (b) seed-build lane grant to land + rebuild
the Rust seed parser, e.g. `cd src/compiler_rust && cargo build --release &&
cp target/release/simple.exe ../../bin/simple.exe`, followed by the matching
pure-frontend change and the negative coverage this record already demands
(`cross_query.spl:137` shape in
`test/01_unit/compiler/parser_leading_operator_continuation_spec.spl` FIRST).

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with lane compiler6: OPEN/BLOCKED. Same-indent +/- continuation still fails on this lane binary (by seed design, binary.rs indent_required, citing this record cross_query.spl:137 hazard); the record itself demands a disambiguation rule, which is a grammar-owner decision, plus a seed rebuild. No in-lane change.


## Addendum 2026-11-28 (lane p3-wb, work/p3-sweep1b-20261128)

**Still OPEN, BLOCKED on a grammar-owner decision.** Repro still fails (`found Plus`). The seed rejects same-indent +/-/* deliberately because of the `-1` implicit-return hazard (cross_query.spl:137). No semantics invented here.

## Resolution 2026-11-29 (owner decision 2026-11-29)

Per owner decision 2026-11-29: a line starting with ANY binary operator (`+`, `-`, `*`, `/`, `%`, `**`, `|>`, `and`, `or`, comparison ops, `??`, `as`, bitwise/shift ops, etc.) at the SAME indent as the previous expression line continues that expression. A unary `-1` intended as a standalone/implicit-return line at the same indent must now be written `return -1` (and same-indent `*ptr = v` after an expression line is written `(*ptr) = v`).

Implemented in both front ends:
- **Rust seed parser** (`src/compiler_rust/parser/src/expressions/binary.rs`, `postfix.rs`, `parser_helpers.rs`): removed `indent_required` / `peek_indented_operator_continuation` restriction on `+`/`-`/`*`/comparison/`??`, added same-indent/leading continuation for `**` and `as`.
- **Pure-Simple frontend** (`src/compiler/10.frontend/core/lexer_struct.spl`, `tokens.spl`): `leading_op_continues` now uses `indent_level < current_indent`, added `next_nonblank_line_from` so blank/comment lines agree with `handle_indentation`, routed `|>`/`||` through `leading_op_continues`, and added `TOK_KW_TRUE`/`TOK_KW_FALSE` to `token_can_end_expr`.
- **Codebase audit**: rewrote standalone same-indent `-x` lines across `src/` and `test/` (including `cross_query.spl:140`, `core_process.spl:657`, `core_array.spl:791`, `pixel_format.spl:19`, etc.) to `return -x`, and `(*ptr) = ...` in `interrupt.spl` and `arena.spl`.
- **Tests & docs**: updated `leading_operator_indent_gate.rs`, `leading_comparison_continuation.rs`, `multiline_shapes_test.rs`, added `test/01_unit/compiler/parser_same_indent_leading_operator_continuation_spec.spl`, updated `doc/07_guide/quick_reference/syntax_quick_reference.md`.

Status is `fix-implemented-verification-pending` until a full self-hosted Stage-2/Stage-3 build verifies the pure-Simple frontend directly.

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `fixed` — verified both Rust seed (`bin/local/simple` runs same-indent `+` repro -> `xqy` rc=0, compiles `wm_optimization.spl` rc=0) and pure-Simple frontend (`lexer_struct.spl:398`); `parser_same_indent_leading_operator_continuation_spec.spl` 5/5 PASS and `parser_same_indent_leading_operator_frontend_parity_spec.spl` 5/5 PASS.
