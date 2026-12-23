# Native code loses the value of a compound assignment to an f32 field

**Status:** OPEN (P1)
**Found:** 2026-12-24, review 82 of `work/rel100-f32-literal-c21f` (programs in `fx82/` of the review)

## What happens

`p.v += x`, `p.v -= x`, `p.v *= 2.0` and `self.v += 0.1` on a field declared f32 give 0 in native code; the interpreter is right. f64 and i64 fields are right. `p.v = p.v + x` is right since decision 13 (250 for 750 before). Place: the read-modify-write of compound_field_mir_type, mir_lowering_stmts.spl:3515-3533. Programs: review 82, fx82/e.spl and b6.spl. Same on the base of the decision 13 branch. Related: f32_struct_field_reads_as_zero_2026-08-17, llvm_f32_param_field_garbage_2026-12-09.

## Repair

Not done.
