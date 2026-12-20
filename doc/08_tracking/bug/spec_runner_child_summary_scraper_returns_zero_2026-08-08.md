# `parse_child_example_summary` returns has_summary=0 on every run — a silently dead scraper (2026-08-08)

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Status

OPEN. Filed, not fixed — found while root-causing
`spec_runner_describe_tail_expression_exit_code_2026-08-08.md`, which does not
depend on it.

## Symptom

`parse_child_example_summary(combined)`
(`src/app/test_runner_new/test_runner_single.spl:371`) returned
`has_summary = 0` on **every** probe run — passing and failing, bare-`describe`
and `fn main()` shapes, 1-example and 3-example specs. It is not a
singular/plural mismatch (a 3-example spec also returns 0).

Yet the combined text demonstrably contains both tokens. Instrumented:

```
ZZSCRAPE has_example=true has_failure=true stdout_len=188 stderr_len=149
test-runner debug: ... has_sum=0 sum_p=0 sum_f=0 ...
```

So `combined.contains("example")` and `combined.contains("failure")` are both
true while the per-line scan that requires both on one line yields nothing.

## Why it matters

This is the same family as the truncation bug (`spec_harness_truncated_output_
false_red_2026-08-08.md`): **a text scraper that silently returns zero, which
downstream logic then reads as "no evidence" rather than "scraper broken."**

`has_summary` gates the primary pass/fail seeding at the final `else`:

```
passed = if has_summary == 1: summary_passed else: (if exit_ok: 1 else: 0)
failed = if has_summary == 1: summary_failed else: (if exit_ok: 0 else: 1)
```

With it permanently 0, the runner's headline counts come entirely from the
child's exit code plus the ✓/✗ glyph tally and the undercount clamps — the
summary line, and the fail-closed logic written around it, are inert. The
comment at :372 describing a fix for "last-wins let a passing final describe
erase earlier failures" is guarding code that never runs.

## Candidate causes (not yet discriminated)

1. **ANSI escapes.** The line is literally
   `\e[32m1 example, 0 failures\e[0m`. `extract_number_before` scans digit runs
   in the prefix and keeps the **last complete run**, so `\e[32m1 ` yields `1`
   correctly — but a line whose number is immediately preceded by a color code
   with no intervening digits/space could take the color code (`32`, `31`, `0`)
   as the number. Worth hardening regardless.
2. **Stream/line splitting.** Child stdout is only 188 bytes and stderr 149;
   the `1 example, 0 failures` line visible in the 95 KB parent log is largely
   parent-side compile-warning noise, so the exact byte layout of the captured
   line (and whether it survives intact on one `\n`-delimited line in
   `combined`) needs confirming.

## Repro

```
SIMPLE_TEST_RUNNER_DEBUG=1 bin/simple test <any *_spec.spl>
```
and read the `test-runner debug:` line's `has_sum=` field. (That level-gated
debug line was added alongside the tail-expression fix; default off.)

## Fix bar

Do not merely make the scraper parse — add a discrimination proof that
`has_summary` flips to 1 and that `summary_failed` tracks a real failure, plus a
check that a *broken* scraper cannot read as "clean". A scraper that returns
zero on both "no summary" and "unparseable summary" is the defect shape here;
those two cases need distinct signals.

## 2026-08-17 test-lane note (src/ scope — diagnosis only, not fixed here)
Still present: `parse_child_example_summary` defined at
`src/app/test_runner_new/test_runner_single.spl:416`, called at :1036.
Concrete lead from today's captured child output: the summary line the scraper
looks for is ANSI-coloured, e.g. `\x1b[31m12 examples, 1 failure\x1b[0m` /
`\x1b[32m6 examples, 0 failures\x1b[0m`. The predicate
`line.contains("example") and line.contains("failure")` matches, so any
`has_summary=0` must come from `extract_number_before(line, "example")` failing
to skip the leading escape sequence — that helper is where to instrument first.
Note also that the runner already has a second, working path
(`SPEC FILE VERDICT` / `warning: child exit 1 contradicted by a clean SPEC FILE
VERDICT; trusting the verdict`), which is why a dead scraper is silent.


## Triage 2026-11-25 (release/1.0.0, Windows host) — still open, runtime verification blocked

Code inspection of the current `extract_number_before`
(`src/app/test_runner_new/test_runner_single.spl:619`) shows the ANSI hazard
from candidate cause 1 is handled: it keeps the **last complete digit run**
before the keyword, so `\e[32m1 example, 0 failures\e[0m` parses as
examples=1 / failures=0 and `\e[31m12 examples, 1 failure\e[0m` as
examples=12 / failures=1. That was already the documented behavior on
2026-08-08, so candidate cause 2 (stream/line splitting — the tokens landing
on different `\n`-delimited lines of `combined`, or the summary line not
surviving into the captured child output at all) remains the live suspect,
exactly as the 2026-08-17 note suspected.

Runtime confirmation is environment-blocked on this host: `bin/simple.exe
test` (the only lane that exercises `parse_child_example_summary` end-to-end,
including the `SIMPLE_TEST_RUNNER_DEBUG=1` `has_sum=` field) fails repo-wide
at release/1.0.0 HEAD with `unknown decorator '@representation_boundary'`
(known seed/source inconsistency), and importing `test_runner_single` from a
plain `run` probe hits the same decorator in `test_runner_client.spl`. The
"silently returns zero" defect shape also still exists in the source
(`(0, 0, 0)` return for both "no summary" and "unparseable"), so the fix bar
(discrimination proof + distinct signals) is unmet. Record stays OPEN;
next step is unchanged — run `SIMPLE_TEST_RUNNER_DEBUG=1 bin/simple test
<any *_spec.spl>` on a host with a working runner and read `has_sum=`.
