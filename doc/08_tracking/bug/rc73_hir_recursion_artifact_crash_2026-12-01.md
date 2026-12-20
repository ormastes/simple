# RC73 recursion-shaped input crashes during HIR lowering

Date: 2026-12-01. Status: open artifact incident; no repository fix claimed.

## Artifact and operation

Published tag `rc-1.0.0-rc.73`, Windows x86-64 GNU, declares
`cli_role: full_cli_xray_compiler`. The downloaded executable is 60,327,936 bytes,
SHA-256 `151be9efe0a710455a1a557d9e482ef512294981f8829fb2e231050ecc5b19cb`.
Its published provenance names `cfee5deb62f144289837451fbbd45c94454af84e`; the
published WA log also describes delta objects/workarounds. That commit alone
is not asserted as a complete clean source identity for the patched binary.

The fixture comes from `scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs`
at `27440e1c1fd3bf05c0951e0d0fdde8ac03dce098`. Only the `fib(28)` argument and
`fib28=` label are parameterized to 20. Fixture SHA-256:
`b1d5232ad17292e169124ac383b1dccfd8346e741c113b7cb04123df8228cb0b`.
The small owned Git project is committed at `44aef26fdeafcfbaae1d4b41df43dbfc010383e8`.

Command: the identified binary `run src/main.spl`, with execution mode
`interpret`, execution receipt enabled, JIT strict/spec entry disabled, and
bootstrap delegation/stub fallback disabled. The expected line is `fib20=6765`.
Each artifact was probed once, bounded at 90 seconds and 1 GiB observed RSS.

## Observed result and control

RC73 exited naturally with signed code `-1073741819` (`0xC0000005`), without
expected output or a final execution receipt. Its last progress was HIR lowering
of module `main`, after entry diagnostics reported zero errors. This is a
compiler-process crash during lowering, not evidence that executing recursive
user code overflowed its stack.

The same fixture and interpreter request on RC71 MSVC, SHA-256
`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`, exited 0,
printed `fib20=6765`, and reported actual interpreter execution with fallback false.
This control does not establish a general GNU/MSVC ABI explanation or reproduce
the historical RC72 failure on its original host.

## Existing crash evidence

Windows Application event 1000 records module offset `0x1a981af`. The executable's
preferred image base is `0x140000000`; its embedded COFF symbol table places the
preferred address `0x141a981af` inside `HirLowering.lower_hir_expr`, in
`compiler.hir.hir_lowering._Expressions.expression_core`, at function offset
`0x249f`. Static disassembly identifies `movq (%rdx), %rax` at that address,
after low-tag masking/selection. No register values, stack trace or source line
were recovered; `addr2line` returned `??:0`. The invalid value and root cause
remain unproven. No pointer/ABI patch was guessed and the failing process was
not relaunched for another capture.

Raw evidence remains under `build/jit-loader-evidence/rc73-distribution-audit/`:
`rc71-fib20-interpreter.*`, `rc73-fib20-interpreter.*`, `crash-event.xml`,
`symbols.txt`, provenance, published WA log and the canonical fixture template.
See the [qualification audit](../../09_report/compiler/jit_loader_runtime_qualification_audit_2026-12-01.md).
Native JIT and performance qualification receive no credit from these probes.
