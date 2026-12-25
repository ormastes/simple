# Native code loses the value of a compound assignment to an f32 field

**Status:** CLOSED 2026-12-25 (native build with the rc.83 compiler right, S2C without the repair wrong; `doc/08_tracking/evidence/vpclean_r3a_2026-12-25.md`)
**Found:** 2026-12-24, review 82 of `work/rel100-f32-literal-c21f` (programs in `fx82/` of the review)

## What happens

`p.v += x`, `p.v -= x`, `p.v *= 2.0` and `self.v += 0.1` on a field declared f32 give 0 in native code; the interpreter is right. f64 and i64 fields are right. `p.v = p.v + x` is right since decision 13 (250 for 750 before). Place: the read-modify-write of compound_field_mir_type, mir_lowering_stmts.spl:3515-3533. Programs: review 82, fx82/e.spl and b6.spl. Same on the base of the decision 13 branch. Related: f32_struct_field_reads_as_zero_2026-08-17, llvm_f32_param_field_garbage_2026-12-09.

## Repair

`f32_slot_local_v1` (`src/compiler/50.mir/mir_lowering_stmts.spl`): an f64 value on its way into a field declared f32 is rounded to f32, in a field assignment (also compound, where the sum is a double) and in a constructor. An f32 field keeps float bits in its word; the 64 bits of a double were written there (IR: `bitcast double ... to i64`, `store i64`), and the read takes the low 32 bits.

`test/01_unit/compiler/mir/f32_field_store_native_repro_spec.spl` with the fixture `test/fixtures/compiler/f32_field_store/store.spl`, compiled, linked and run: before `compound 0 0 0 0`, `ctor 0 0 0`; after `compound 1500 400 1000 501`, `ctor 500 500 1`, equal to the interpreter. f64 fields and `p.v = p.v + x` unchanged.

The implicit f64 to f32 store stays undecided as a rule (decision 13); here the value is rounded, as every other native f32 store and the interpreter do. Not run: Cranelift, a self-hosted binary, a field of a class behind an optional, a generic field.
