# Stage 2 interpreter cannot run the OpenSBI guest boot scenarios

- **Status:** OPEN (P2) — 2026-12-12 · TODO 1215

The standalone test runner with the admitted `fc692e0cd66f` compiler reached
`test/03_system/app/simpleos/feature/simpleos_rv64_opensbi_guest_boot_spec.spl` in interpreter mode and reported
`unbound extern function: rt_process_run (no runtime binding)`.
Both scenarios call `std.io_runtime.process_run` (lines 19 and 25). The first
call runs the serial fixtures and needs no guest or firmware checkout.

## Reproduction and diagnosis

From the repository root, set `SIMPLE_BINARY` to the admitted Stage 2 compiler
and `SIMPLE_LIB=src`. Run the matching standalone runner with
`simple_test_runner test/03_system/app/simpleos/feature/simpleos_rv64_opensbi_guest_boot_spec.spl --mode=interpreter --assert-ran`.
The Linux implementation in `src/lib/nogc_sync_mut/io_runtime.spl` calls
`rt_process_run`. At release revision `f6046f7a83a6`,
`src/compiler/70.backend/backend/interpreter_run_abi.spl` dispatches
`rt_process_run_timeout` but has no matching plain binding.
A bounded call may unblock this spec. It would leave the plain API defect open.

## Acceptance

Verify a plain interpreted process call preserves stdout, stderr and a nonzero
exit code. Record the compiler revision and regression result before closing
this bug. Track the two guest boot scenarios separately in TODO 1215.

The direct shell run passed four evaluator fixtures and eight live markers
([#16260](https://github.com/ormastes/simple/pull/16260)). The native retry
left no recoverable case verdict. [#16375](https://github.com/ormastes/simple/pull/16375)
adds the CI toolchain dependencies. The [hosted boot job](https://github.com/ormastes/simple/actions/runs/48942779429)
runs shell gates and cannot establish an SSpec pass.
