# Stage-2-built tool prints _cli_eprint text on stdout with no newline

**Status:** OPEN (P2)

- Severity: P2, open
- Found: 2026-12-24, lane rel100-smf-run

## Observed

simple_smf_run built by Stage 2 (efde393263a, not admitted) writes its usage and error text with write(1, ...) and without the trailing newline, although _cli_eprint calls stderr_write twice (message, then newline) and rt_stderr_write in runtime_native.c:5205 targets stderr. Scripts that read stderr see nothing.

## Evidence

2026-12-24 rel100-smf-run: strace -e trace=write simple_smf_run shows write(1, 'usage: simple_smf_run <file.smf>'..., 42) = 42 and no second write. Cause not looked for. scripts/check/check-smf-image-native.shs accepts the message on either stream because of this.
