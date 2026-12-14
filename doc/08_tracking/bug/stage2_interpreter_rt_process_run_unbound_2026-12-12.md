# Stage 2 interpreter cannot run the OpenSBI guest boot scenarios

- **Status:** FIXED (P2) — 2026-12-13 · TODO 1215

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
600 seconds during native compilation.

## Direct verification on 2026-12-13 (KST)

The admitted Linux aarch64 Stage 2 compiler from
`9af2176f7e5a3d464d97076d36c92bb2b2c12446` includes the fix in
`11aa6bf1720`. Its SHA-256 matched the admission record
(`3530c42578056182837fcd11a9e3c781d2fdc3331b5b7fa77b966e1af2d210b6`).

At checkout `ea7cd4e746e`, the verifier extracted the plain process fixture
from `native_interpreter_gaps_spec.spl` and changed its entry point to print
the return value. With the admitted binary as `$SIMPLE_BINARY`,
`SIMPLE_LIB=src "$SIMPLE_BINARY" run test/rv64_process_evidence.spl`
exited 0. The temporary file contained the following program.

```simple
extern fn rt_process_run(cmd: text, args: [text]) -> (text, text, i64)
fn main():
    val r = unsafe(capabilities: [ffi]):
        rt_process_run("/bin/sh", ["-c", "printf 'out with spaces'; printf err >&2; exit 7"])
    print r[0] + "|" + r[1] + "|" + r[2].to_text()
```

The observed stdout line was exactly `out with spaces|err|7`. This verifies
the two output streams and the child exit code for the plain binding.
The full native gap suite did not run. TODO 1215 still requires both SPipe
scenarios.

The direct shell run passed four evaluator fixtures and eight live markers
([#16260](https://github.com/ormastes/simple/pull/16260)). The native retry
left no recoverable case verdict. [#16375](https://github.com/ormastes/simple/pull/16375)
added Clang and LLD. [Run 48942779429](https://github.com/ormastes/simple/actions/runs/48942779429)
failed because the runner lacked `qemu-system-riscv64`.
[PR #16456](https://github.com/ormastes/simple/pull/16456) selects the split
QEMU package where available. [Run 48980038950](https://github.com/ormastes/simple/actions/runs/48980038950)
passed the firmware, image header, eight guest markers, hello-world and
NVFS checks. These shell results leave both SPipe cases unverified.
