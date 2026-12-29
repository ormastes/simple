# `simple run` stops a container job: `rt_file_atomic_write_mode` is unbound

- **Status:** fixed in source; not yet run in a released compiler
- **Severity:** P2
- **Found:** 2026-12-28, rc-1.0.0-rc.87 linux-x86_64 on source `44df2b00f9d`, plan step S0 of
  `doc/03_plan/infra/simple_ci/00_report.md`

`simple run test/02_integration/app/ci/pipeline_runner_spec.spl` stopped at the fifth example with
`unbound extern function: rt_file_atomic_write_mode (no runtime binding) at :60:8`. The OCI provider
writes its intent journal with that call, so no `native-container` job can run in the interpreter, and
the abort also hides the three examples that follow. `rt_file_atomic_write_last_error`, which the
provider reads when a journal write fails, had no arm either.

Fix: two arms in `src/compiler/70.backend/backend/interpreter_run_abi.spl`.
Spec: `test/01_unit/compiler/backend/native_interpreter_gaps_spec.spl`.

Verified: a native program built by rc.87 from the fixed source called both arms. The write succeeded with
mode 0600, a call with one argument was refused, and a write onto a directory returned false with a nonzero
error word. Not verified: the spec file itself (its native build passed 50 minutes without finishing), lint
on the changed files (no verdict), and `pipeline_runner_spec` with the fix in place.

## A second finding: a memory-only scope hides this

With `systemd-run --user --scope -p MemoryMax=...` and no cpu property, the scope has only the `memory`
and `pids` controllers. The provider then answers `rootless-cgroup-v2-controllers-unavailable` and the
job is BLOCKED before it reaches the write. Podman itself does apply `--cpus` from such a scope, so the
refusal is stricter than the host needs. It fails closed, so it is recorded here and not changed.
Add `-p CPUWeight=100` to the scope to test the container lane.

The BLOCKED receipt of 2026-12-04 (attempt 0, exit -1, also in a memory-capped scope) looks the same,
but its reason was not recorded.

## Not confirmed on current source: `dict key not found` in an older self-hosted build

A stage 4 compiler built on 2026-12-20 from `dd6ad615d4f` ran the same spec differently: two examples
passed, the third FAILED, then the run stopped with
`dict key not found at src/lib/common/contracts/orchestration/ci_v1.spl:255:64`
(`templates[node.job_template_ref]`). rc.87 passes that example. A small function-and-dict program
passed on both compilers, so there is no reduced case. No self-hosted full compiler of the current
source was available to test. Run the whole spec with one before closing this record.
