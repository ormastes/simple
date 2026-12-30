# No workflow builds simple_trace_runner, so its native build is not proven

- **Id:** simple_trace_runner_native_build_not_proven_2026-12-31
- **Severity:** P3
- **Status:** open
- **Kind:** build coverage

## State

`simple_trace_runner` (`src/app/test_runner_new/trace_runner_main.spl`) is the program that `SIMPLE_TRACE_WORKER` names.
#22514 split it from `simple_test_runner`. It is in no tool set of `cross-compile-platform-tools.shs`, and no workflow asks for it by name.

- Proven: `--help` and the specs run in the interpreter.
- Not proven: that it builds natively, and that the built program qualifies a trace.

## Why it was not added to a tools run

It still holds the compiler: a static import count gives 1705 source files.
`simple_test_runner` had 1773 by the same count before the split, and its build missed the 4 h 40 limit of the tools workflow.
A build of nearly the same source set would most likely end the same way, after holding a hosted slot for that time.

## Effect

Trace qualification needs a local build of this program. No CI, landing or release script calls trace qualification today.

## Next step

Build it once where no such limit applies, or with a filled build cache:
`cross-compile-platform-tools.shs --platform linux-x86_64 --tools simple_trace_runner`. Then run one qualification with it.
