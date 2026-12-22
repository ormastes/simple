# Compiled lanes: an f32 literal operand keeps its f64 value

Status: verification_pending

Found 2026-12-22. P1, fixed in aaa76f271ae, waiting for a landed-seed run.

`val x: f32 = 0.1f32` then `x == 0.1f32` was false on strict JIT, Cranelift
native and LLVM native (true on the interpreter), and
`0.1f32 + 0.2f32 - 0.3f32` gave 5.551115e-17. MIR lowering emitted the literal as
an f64 constant and never narrowed it.

Spec: `test/01_unit/compiler/jit/float_literal_f32_width_spec.spl`, 0/2 before, 2/2 after.
