# Stage-2-built tool prints _cli_eprint text on stdout with no newline

**Status:** FIXED (P2, 2026-12-27)

- Severity: P2, fixed
- Found: 2026-12-24, lane rel100-smf-run

## Observed

simple_smf_run built by Stage 2 (efde393263a, not admitted) writes its usage and error text with write(1, ...) and without the trailing newline, although _cli_eprint calls stderr_write twice (message, then newline) and rt_stderr_write in runtime_native.c:5205 targets stderr. Scripts that read stderr see nothing.

## Evidence

2026-12-24 rel100-smf-run: strace -e trace=write simple_smf_run shows write(1, 'usage: simple_smf_run <file.smf>'..., 42) = 42 and no second write. Cause not looked for. scripts/check/check-smf-image-native.shs accepts the message on either stream because of this.

## Resolution (2026-12-27, Wave 2E-1)

- Root cause: `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` unconditionally intercepted direct calls to `_cli_eprint` and routed them to `rt_print` (stdout, no trailing newline), bypassing `src/app/io/cli_ops.spl:152`.
- Fixed to call the real `_cli_eprint` when defined in scope (`not self.is_known_top_level_function(...)`) and fall back to `rt_eprintln` (stderr + newline) only when unresolved.
- Verified natively: `test/01_unit/compiler/mir/cli_eprint_stderr_newline_repro_spec.spl` and `test/01_unit/compiler/mir/cli_eprint_stderr_newline_prevention_spec.spl`.
