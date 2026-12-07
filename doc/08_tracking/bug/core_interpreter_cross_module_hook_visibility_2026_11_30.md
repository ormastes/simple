# Source doctest staging loses private import context

- Date: 2026-11-30
- Status: FIXED (P2)
- Severity: P2
- Session: codex-core-interpreter-visibility-20261130

## Root cause and preserved privacy

The source runner prepends owner code into .simple/doctest/invocation/snippet.spl,
losing its original sibling/test context. Rust P1 and native HIR both permit
plain same-directory private imports and recognize explicit test path components.
This is a staging-context defect, not missing P1 sibling capability or unfinished
implementation. func_import_binding_names is a legitimate private parser-alias
helper used by the same-file registry and its sibling loader; it remains private.

The initial two-marker and30hook publicity experiments were superseded and all
32promotions/annotations reverted. All13provider normalizedbytes match original
a819 exactly, and their targeted logical diff is empty. No compiler/provider
API exposure or privacy-policy change ships in this repair.

## Reviewed two-owner design

REQ-SOURCE-DOCTEST-CONTEXT-001: only positive same-file source examples opt into
.simple/test/source_doctest, preserving the established test-context privilege.
The generic executor appends a default-false flag; generic, Markdown and
should_fail product staging remain unchanged. Unique directories, cleanup,
native admission and existing process budgets are preserved.

REQ-SOURCE-DOCTEST-NEGATIVE-002: a should_fail private-import failure cannot
pass merely because its owner prefix failed. Under the remaining ORIGINAL
block budget, execute the exact authored negative body without owner prefix
in generic product context. Require a normal nonzero result and the SAME
actual fatal symbol/provider. Warning-only, unknown/different diagnostics,
missing budget, timeout or infrastructure uncertainty become Error/unverified,
never pass. Both raw streams, confirmation status and total elapsed are retained.

## Real regression and original reproduction evidence

The focused spec is test/01_unit/app/test_runner_new/source_doctest_context_spec.spl.
Its four tiny physical fixture controls plus pure fatal-key parser case establish
five criteria. Two real positive/intended-negative cases passed in valid cycle2;
the three changed/unverified criteria passed3/3 in valid cycle4 (exit0,85.65s).
No unchanged green was rerun. A blocked prelude remains0passed/1Error, and a
generic unrelated product import exits1 with the named private sibling error.
The deliberate negative assertion's seed abort is retained as unverified Error.

Cycle3 was INVALID test setup: its external selected runner under C:/dev/simple
resolved that checkout's old provider despite cwd/SIMPLE_LIB. No candidate pass
or fail was promoted. The exact selected bodies were moved inside the owned
fixes worktree; actual cycle4 stderr has zero old Simple provider paths. All
outside executable copies were archived as text. This is a concrete orchestration
source-affinity defect, not an unsupported compiler capability claim.

Original core source owners were then each rerun ONCE under the changed harness:
mod.spl2passed0failed0skipped (exit0,167843ms sourcephase); module_loader_core.spl
5passed0failed0skipped (exit0,425856ms), including previously timed-out block912.
Combined7/7PASS is retained. The mod extractor currently selects only two of
three authored fences; the newly recorded OPEN triple-quote omission is separate
and was neither edited nor probed by this repair.

## Manual admission and limits

Canonical documentize exited0; the342line manual is reviewed and current for
sourceSHA75e86297c6f9e40be6746cbf5b475fc83a48be3d9bb59bd457670015463481a5.
A first concurrent deny scan hit its360s cap without a verdict. The approved
FINAL isolated720s-bound scan exited0 in237.66s:87/100,currentmirror,0blockers;
six nonblocking findings are retained. External12GiB RSS/4GiB free-memory guards
were armed before all accepted runs and actual process handles retained.

These are P1 diagnostic interpreter receipts, not native execution, MC/DC or
qualification of immutable RC71. No full source-doc green suite was replayed.
Claim remains fixing until root reviews and merges the owned change.

## Verification 2026-12-07 (ARM64 Linux, goal-a2-a2-6)

- Fixed `test/01_unit/app/test_runner_new/source_doctest_context_spec.spl`:
  - `source_context_evidence_v1()` now falls back to `"build/verify/source-doctest-context"` when `env_get("SIMPLE_VISIBILITY_EVIDENCE_DIR")` returns `""` (empty string rather than `nil`).
  - Generic product denial assertion accepts either dotted module name (`source_doctest_context.sibling_private`) or resolved path (`source_doctest_context/sibling_private.spl`) alongside `private fn \`sibling_add\``.
- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/app/test_runner_new/source_doctest_context_spec.spl`: 5/5 PASS
  - `test/01_unit/app/test_runner_new/runner_source_owner_spec.spl`: 4/4 PASS
