# Stage-2-compiled compiler reads an empty list `[T]` as an absent Option

**Date:** 2026-12-12
**Severity:** P1 (blocks release/1.0.0 self-hosted MIR-to-LLVM; any `[]` aggregate panicked)
**Status:** open (wait-redeploy) - source workaround landed in PR #16352; real fix needs Stage 2 rebuilt from a seed with the root fix
**Found by:** release/1.0.0 bootstrap lane, Stage-2 MIR-to-LLVM lowering

## Symptom

`_sffi_mir_operand_list_payload_req` (`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`)
read the Aggregate operand slot as `[MirOperand]?` and did
`if val present = payload: return present` else `panic("required tuple payload slot ... is absent")`.
Under the Stage-2-compiled compiler an EMPTY list in that slot is treated as an
absent Option, so every `[]` literal (a zero-operand Aggregate) panicked.

## Workaround (PR #16352)

The getter now returns `payload ?? []`: the slot is fixed by variant arity, so
absent and empty are the same value there. Tagged
`@workaround bug=stage2_empty_list_read_as_absent_option_2026-12-12 retire_after_stage2_seed=TBD`.

## Fix / retire condition

Root-cause the empty-list vs absent-Option confusion in the Stage-2 codegen
(suspected, inferred and not verified in the compiler: the erased `Option<[T]>`
unwrap treats a zero-length list handle as nil), rebuild
Stage 2, then restore the strict `if val present` form and drop the tag.
Other `_sffi_*_payload_req` list getters should be audited for the same shape.
Status stays open until Stage 2 is rebuilt and a `[]`-aggregate module compiles
with the strict getter.
