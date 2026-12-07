# Comment triple quotes silently drop source doctest fences

- Date: 2026-11-30
- Status: FIXED (P2)
- Severity: P2
- Session: codex-comment-triplequote-20261130
- Owner: src/lib/nogc_sync_mut/test_runner/doctest_runner.spl:75

## Cause and exact repair

The extractor checks triple-quote text before comment-marker/fence handling.
In comment-coded multiline strings it toggles real docstring state and clears
an active block. Paired-inline delimiters instead take an early continue and
drop the assignment line. Quote text in comment prose can hide a later fence.

REQ-SOURCE-COMMENT-QUOTES-001 is repaired with exactly one recognized-comment
guard: # and triple-slash comment lines do not enter the actual docstring
transition. Existing comment-fence and real docstring processing is preserved.
No staging-context, compiler/provider API or authored example body is changed.
The independent staging-context repair was already committed as d4cd2dc8098.

## Five real parser cases

Canonical extract_doctests reads five physical fixture files under
 test/fixtures/test_runner/comment_triplequote. Exact bytes, fence lines and
should_fail/output fields are asserted for comment multiline quotes,
paired-inline quotes, prose quotes, triple-slash multiline quotes and actual
function-docstring parity. The parser is not copied into the regression.

The focused spec test/01_unit/app/test_runner_new/comment_triplequote_spec.spl
executed five scenarios once:5passed0failed, actual native process exit0,
29824ms test phase/86.73s wall. Fixtures use explicit LF byte streams to make
exact code/indentation expectations platform-independent. Raw extraction is
retained before assertions. No passing case was rerun.

## Only the newly uncovered real example

interpreter/mod.spl has authored simple fences78/92/104. Comment quote lines
82/87 formerly discarded fence78. Existing92/104 PASS receipts were retained;
only newly exposed78 was executed. Canonical extraction now finds3blocks;
selection by exactline78 yielded1case. Actual production build_spl_doctest_code
received the real owner prefix and exact authored311byte dt.code, and actual
execute_doctest_child_v1 used source_doctest_context:true. Existing positive
classification and empty expected-output handling were preserved.

The selected runner and all executable temporary source are physically inside
the owned fixes worktree .simple/test. Owner raw/runtime-text SHA256 match:
e9a6f6717e2e95b7899ca301787b440730586eb0d5a534d1571b4e6d1bf4980f.
Exact extracted-code SHA256:
ed3a65208867a1d226865cc3ef0cb47902612f9d2eabe635da6250d5397436d7.

Actual selected child exit0/classificationPassed; parent1passed0failed and
actual process exit0 (135476ms phase/187.91s wall). There is no authored value
or output oracle for this sample, so this proves canonical runnability only.
Actual stderr records an outer producer whole-module interpreter fallback:
HIR/JIT cannot select is_unix among four co-compiled definitions. The caller
nogc_async_mut/spec/condition.spl already selectively imports it via the
spec.env_detect facade. This is collateral import-origin/ambiguity debt,
not a missing-import fix or evidence of native JIT/Fibonacci55 correctness.
The raw fallback is retained. Existing related collision debt is documented
in compiler_cross_module_private_symbol_collision_2026-06-16.md; the older
jit_co_compiled_definition_ambiguity_debt_2026-09-15 record is superseded/closed.
No duplicate compiler fix, family pin or automatic in-development tag was made.

## Manual and scope qualification

Canonical documentize exited0 in151.10s;259line manual reviewed/current for
sourceSHA882c4dbefe9cdd564b1228b560a64757d7a6c27a5e848d9538fb4da665d8608b.
One final isolated --no-cache --deny-severity blocker scan exited0 in151.75s:
93/100,currentmirror,0blockers,5nonblocking findings retained. External12GiB
RSS/4GiB free-memory guards were armed before each producer and actual process
handles retained. All input/source/code bindings and raw streams are retained.

This is P1 diagnostic evidence, not native/ABI/MC/DC qualification. No old92/104,
other seven staging-context passes, or whole121source green corpus was rerun.
A larger corpus discovery delta is not claimed by this scoped regression.
Related compiler module-surface skeleton comment-quote bug is a different owner:
module_surface_skeleton_comment_triple_quotes_2026_10_25.md.

## Verification 2026-12-07 (ARM64 Linux, goal-a2-8)

- Verified recognized-comment guard in `src/lib/nogc_sync_mut/test_runner/doctest_extract.spl:43`; repaired empty `env_get("SIMPLE_COMMENT_EVIDENCE_DIR")` fallback in `comment_triplequote_spec.spl`.
- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/app/test_runner_new/comment_triplequote_spec.spl`: 5/5 PASS
  - `test/01_unit/lib/nogc_sync_mut/test_runner/doctest_comment_triplequote_prevention_spec.spl`: 2/2 PASS
