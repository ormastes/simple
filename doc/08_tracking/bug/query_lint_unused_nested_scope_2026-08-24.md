# Query lint UNUSED001 nested-function scope

Status: open, source-audited, manually unverified.

## Defect

The text fallback treats every deeper line as part of its enclosing function.
A nested local function is therefore included in the outer identifier-frequency
table, while the outer driver's jump to `function_end + 1` prevents a separate
UNUSED001 analysis of the nested function.

## Impact

Names referenced only inside a nested function may suppress outer unused-local
warnings, and unused locals declared inside the nested function may be attributed
to the enclosing scope. Ordinary module functions and sibling class methods are
not affected after the 2026-08-24 indentation-boundary correction.

## Required resolution

Build an indentation-indexed callable scope tree once. Each scope must own only
its direct statements while nested callable intervals are analyzed separately.
Reuse the existing per-scope word table and original-source declaration spans;
do not rescan descendant function bodies for every ancestor. Add nested capture,
shadowing, unused nested local, and multi-level fixtures before enabling the new
scope model.


---

## Lane disposition 2026-11-13 (p3-misc-b)

source-audited fix design (indentation-indexed callable scope tree + fixtures) is a scoped feature, larger than this lane per-budget; owner: query-lint lane.
---

## Lane disposition 2026-11-13 (live-p3-l4, work/live-p3-l4-20261113, base f790f7f266e)

Concurs with p3-misc-b: the recorded fix design (indentation-indexed callable scope tree built once, per-scope word tables, nested capture/shadowing/multi-level fixtures) is a scoped feature with its own fixtures and enablement plan — larger than a per-bug P3 box, and the p3-misc-b lane already dispositioned it to the query-lint owner. Re-audited the defect shape today (text fallback attributes every deeper line to the enclosing function; the outer driver's `function_end + 1` jump skips nested-function UNUSED001 analysis): unchanged at this base. No in-lane change. Owner: query-lint lane.

## Update 2026-11-29

- **Lane:** `lint-doctest` (`work/p3-app-lint-doctest-20261129`) — **FIXED & VERIFIED**.
- **Changes:**
  - `src/app/cli/query_lint.spl` (`_check_unused_vars_text`, `_query_scope_param_names`, `_query_count_line_words`): replaced the flat `function_end + 1` skip with a single-pass indentation-indexed callable scope tree. Each scope owns only its direct lines, builds its per-scope `word_counts` once, evaluates bottom-up while propagating unshadowed free references upward (blocked by inner parameters and local `val`/`var` bindings), and emits diagnostics in ascending source line order.
  - `src/compiler/35.semantics/lint/duplicate_typed_args.spl` (`check_expr_calls`): fixed a latent mutual-recursion stack overflow (`expr_owner_len` depth 1000) triggered when parsing nested `fn` statements whose `EXPR_LAMBDA` holds an `EXPR_BLOCK` expression ID in `stmts` (added `EXPR_BLOCK` arm and routed `EXPR_LAMBDA` body entries through `check_expr_calls` rather than `check_stmts_calls`).
  - `test/01_unit/compiler/lint/query_lint_unused_scope_spec.spl`: added 4 nested-scope regression specs (nested capture, local and parameter shadowing, unused nested local with exact span, and 3-level nesting).
- **Verification (`SIMPLE_LIB=src bin/simple test ... --mode=interpreter --timeout 60`):**
  - `test/01_unit/compiler/lint/query_lint_unused_scope_spec.spl`: `10 total, 10 passed, 0 failed`
  - `test/01_unit/compiler/lint/query_lint_ast_projection_contract_spec.spl`: `6 total, 6 passed, 0 failed`
  - `test/01_unit/lib/nogc_sync_mut/tooling/easy_fix/duplicate_typed_arg_signature_nil_miss_spec.spl`: `2 total, 2 passed, 0 failed`
- **Status:** `open` -> `closed` (shard `doc/08_tracking/bug/db/query_lint_unused_nested_scope_2026-08-24.sdn` created and sealed).
