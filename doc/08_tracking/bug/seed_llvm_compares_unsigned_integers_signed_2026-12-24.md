# Seed, LLVM backend: `<` and `>` on `u64` values compare signed

**Status:** closed (fixed in commit `224caf065e38b3dde48c8a7846b7609c74d8b7c9`, verified 2026-12-29 Wave 5H-4). **Severity:** P2 (a wrong branch without a message). **Date:** 2026-12-24

By reading, not run (no seed with the `llvm` feature was built): the integer orderings in
`codegen/llvm/instructions.rs` use `SLT`, `SLE`, `SGT` and `SGE` only. Cranelift chooses signed or unsigned by the operand
types (`codegen/instr/core.rs`, "Native integer comparison"). So with `i: u64 = 0`, `i - 1 < n` is true on LLVM.

Consequence for arrays: `while i < n` with `n = xs.len()` is taken for a proof that `i` is inside `xs`, and the read in the
body has no check of its own. On LLVM the proof does not hold for an index of 2^63 or more.

## Repair (not started)

Choose the unsigned predicate when either operand is an unsigned type, as Cranelift does. Run the same comparisons on both
back ends as the test.
