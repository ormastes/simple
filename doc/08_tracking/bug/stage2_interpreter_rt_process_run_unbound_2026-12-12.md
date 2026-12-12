# Stage 2 interpreter cannot run the OpenSBI guest boot scenarios

- **Status:** VERIFICATION PENDING (P2) — 2026-12-12 · TODO 1215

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

## Fix and verification

[PR #16459](https://github.com/ormastes/simple/pull/16459) routes the plain
call through the existing process owner. Its regression in
`test/01_unit/compiler/backend/native_interpreter_gaps_spec.spl` expects
`out with spaces` on stdout, `err` on stderr and exit status 7.

The pinned runner stopped before executing any case with
`E-DRV-STREAM-MCDC`. An isolated build of the same fixture timed out after
600 seconds during native compilation. Verify with a compiler built from
`11aa6bf1720` or a descendant before closing the bug.

## Acceptance

Verify a plain interpreted process call preserves stdout, stderr and a nonzero
exit code. Record the compiler revision and regression result before closing
this bug. Track the two guest boot scenarios separately in TODO 1215.

The direct shell run passed four evaluator fixtures and eight live markers
([#16260](https://github.com/ormastes/simple/pull/16260)). The native retry
left no recoverable case verdict. [#16375](https://github.com/ormastes/simple/pull/16375)
added Clang and LLD. [Run 48942779429](https://github.com/ormastes/simple/actions/runs/48942779429)
failed because the runner lacked `qemu-system-riscv64`.
[PR #16456](https://github.com/ormastes/simple/pull/16456) selects the split
QEMU package where available. [Run 48980038950](https://github.com/ormastes/simple/actions/runs/48980038950)
passed the firmware, image header, eight guest markers, hello-world and
NVFS checks. These shell results leave both SPipe cases unverified.
