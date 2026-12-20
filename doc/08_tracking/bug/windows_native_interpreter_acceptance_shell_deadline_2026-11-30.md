# Windows host shell exceeded the native interpreter acceptance fixture deadline

- Status: OPEN; interpreter companion candidate is unverified and blocked by
  this failing harness test. No native Simple product acceptance is claimed.
- Date: 2026-11-30 (Asia/Seoul).
- Candidate base: `ba013003bcf6ad916858618a6ff999c25756990f`.
- Isolated branch: `work/phase4-runner-interpreter-20261130`.
- Owners: `scripts/check/phase4-additional-binary-acceptance.py::Evidence.run`
  and `scripts/bootstrap/tests/canonical-interpreter-product-test.shs`.

## Exact final bounded observation

Command:

```text
python -m unittest scripts.check.test_phase4_additional_binary_acceptance.CanonicalInterpreterOwnerTests
```

The final permitted changed-fixture attempt compiled one temporary tiny C
command double with an already installed clang. This is a harness fixture,
not a Simple compiler, replacement interpreter, or Phase4 product. The native
fixture was 66,560 bytes; its compile receipt reported exit 0 and
`timed_out: false`. It passed the native image identity check. The temporary
fixture binary and compilation directory were cleaned after the suite; no
retained fixture hash or product provenance is claimed.

The actual canonical shell acceptance owner then exercised seven modes using
the native command double. It ran through the actual Windows path conversion,
file output comparison, mode-receipt, conflict, parser, help and version checks.
The suite result was **FAIL**, one failing subcase, elapsed **463.545 seconds**.
The valid mode and five other negative modes completed without reported
failures. These results validate harness rejection behavior only.

The failing `empty-help` subcase exceeded the unchanged **120-second** owned
process-tree deadline in `Evidence.run`. Its retained receipt states:

```sdn
exit_status: 1
timed_out: true
```

The shell had already reached an empty `help.stdout` (0 bytes). Retained files
also contain normal and forced program output, all four compilation-conflict
outputs, and the expected parser-error diagnostic. The process cleanup log
records successful termination of owned PIDs 36124 and 21984 under PID 20632,
then PID 20632. No unrelated process was terminated.

The timeout is a **host shell/runner failure**, not proof of a parser defect,
a product accepting empty help, a compiler AV, or a Simple runtime failure.
The negative test deliberately propagates a deadline failure; it never counts
an unrelated timeout as the intended rejection. Root cause remains unresolved;
MSYS process overhead or host load has not been isolated as the causal owner.

## Retained evidence and boundaries

Evidence directory, relative to
`C:/dev/lanes/phase4-runner-interpreter-20261130/`:

```text
build/runner-interpreter-review/native-fixture-failure-empty-help-wmga72ba/
  harness-logs/canonical-owner.command.sdn
  harness-logs/canonical-owner.exit.sdn
  harness-logs/canonical-owner.stderr
  retained evidence/help.stdout
  retained evidence/error.stderr
  retained evidence/forced.stdout
```

The independent five new checker-contract tests previously passed. The final
workflow YAML, changed shell syntax and scoped whitespace checks passed. These
checks do not override the failing shell-owner fixture suite.

Earlier script-double attempts exposed a Git Bash launcher timeout problem
and the fact that Git Bash's executable guard rejects `.cmd`/`.bat` doubles.
Those doubles were removed; the final attempt preserved the production
executable guard with a real native C fixture. This note does not claim those
earlier symptoms explain the final timeout.

The bounded fixture repair budget is exhausted. No timeout increase, skip
after failure, further unchanged retry, production acceptance weakening, seed
fallback, or actual interpreter companion build accompanied this report.
Real companion/core-C linking, canonical native interpreter execution, and
standalone runner green/red/zero BDD qualification remain unrun. Strict full
CLI/capsule admission and the formal Phase3 producer floor are unchanged.
