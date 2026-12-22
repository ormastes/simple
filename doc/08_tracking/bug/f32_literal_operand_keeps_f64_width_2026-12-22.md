# Compiled lanes: an f32 literal operand keeps its f64 value

Status: closed

Found 2026-12-22. P1, fixed in aaa76f271ae, waiting for a landed-seed run.

`val x: f32 = 0.1f32` then `x == 0.1f32` was false on strict JIT, Cranelift
native and LLVM native (true on the interpreter), and
`0.1f32 + 0.2f32 - 0.3f32` gave 5.551115e-17. MIR lowering emitted the literal as
an f64 constant and never narrowed it.

Spec: `test/01_unit/compiler/jit/float_literal_f32_width_spec.spl`, 0/2 before, 2/2 after.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 14, `source_sha=14a0779ff03637ff2035c2c3212c0b8dfc312107`, `--features llvm` seed SHA-256 `45c320ffa853a405de429dcfae75ad2dcb1133148f9efab31dd024041a28a91d`, fix commit `aaa76f271ae`):

- Four-lane probe (`interpreter`, strict `jit`, `cranelift` native, `llvm` native): all print `same=true sum=true zero=true arg=true wide=0.10000000149011612` (`rc=0`).
- `test/01_unit/compiler/jit/float_literal_f32_width_spec.spl`: 2/2 PASS.
- `test/01_unit/compiler/jit/f32_interpolation_digits_spec.spl`: 2/2 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane14_2026-12-22.md`.
