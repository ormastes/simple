# `simple test` aborts when SIMPLE_COVERAGE=1 is set (2026-11-30)

Status: open (seed test runner). NOT a regression of the expect-panic seed (#12822).

## Evidence (same trivial spec, `expect(1).to_equal(1)`)
| seed | `test` plain | `SIMPLE_COVERAGE=1 SIMPLE_EXECUTION_MODE=interpreter test` |
|---|---|---|
| simple-local-20261128f | OK 1/1 | `error: spawned test process did not publish a valid child APK activation receipt` |
| simple-local-20261129b | OK 1/1 | same error |

So the abort predates 29b and is caused by the coverage environment, which the spawned child process
inherits and which keeps it from publishing its activation receipt. The coverage lanes in the container
campaign therefore use `<seed> run <spec>` (the documented form in doc/07_guide/infra/testing/coverage.md),
which works on both seeds. (Without the env var, `test` also works on both seeds, only slowly.)

A heavier spec under coverage with 29b `test` can instead end `exit 143 ... kill_monitor watchdog`
(child-died), the same family of problem.

Not investigated: which runtime/test-runner change introduced it; both seeds show it, so the fix belongs
in the test runner's child-spawn path, not in a 29b rebuild.
