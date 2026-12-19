# Stage-2-compiled compiler reads an empty list `[T]` as an absent Option

**Date:** 2026-12-12
**Severity:** P1 (blocks release/1.0.0 self-hosted MIR-to-LLVM; any `[]` aggregate panicked)
Status: FIXED (2026-12-19 Wave C1-A: retired `@workaround` in `core_codegen.spl`, verified strict getter + Stage-2 LLVM aggregate empty-option probe)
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

## 2026-12-13 native reproduction and predicate tracing

The admitted Linux Stage 2 compiler (bccfa45a5d89) built
`test/fixtures/aggregate_empty_option/main.spl` with LLVM and
`SIMPLE_NO_STUB_FALLBACK=1`. The executable printed `one=1 empty=-1`
and returned 2. The expected output is `one=1 empty=0` and exit 0.

The generated `strict_len` calls `rt_is_present` on the value returned by
`rt_tuple_get`. The former implements written `.?` and intentionally checks
the array length. An independent native probe using `rt_is_some` on the same
slot preserved both lists and rejected nil. The written presence predicate
still rejected the empty list. The runtime predicates already differ correctly.

The frontend inserts an ExistsCheck for a bare binding. Preserve the existing
`binding_explicit_presence` distinction through HIR and its cache so MIR can
select the appropriate predicate. The only list getter matching
`_sffi_*list*payload_req` in the compiler was the one documented above.

A candidate regenerated the codec for 100 declarations. Its native round-trip
build reached MIR lowering and the compiler worker crashed with SIGSEGV
attributed to `compiler.hir.generated.hir_codec` before producing a binary.
The cause is unresolved. Keep the workaround until the rebuilt compiler passes
both the strict fixture and the zero-operand aggregate check.

## 2026-12-13 — condition lowering and interpreter bindings

Commit `96421abd5cd` carried the binding distinction through HIR and expression
lowering. Condition lowering and interpreter let initialization still applied
collection filtering unconditionally. Both now honor the same flag. The
interpreter payload branch lost `Some([])` before the change and retained it
afterward. The HIR walker example also checked explicit `.?` and `None`.

Keep the workaround until a rebuilt Stage 2 runs the native aggregate
fixture with the strict getter and reports `one=1 empty=0`.

## 2026-12-17 Tracking Blocker Sync (Plan 12 P5A-W5)
- Transitioned primary shard status `open` -> `blocked` matching verified `bug_blockers` (`blk_p5a_w3_thor`) receipt in `doc/09_report/evidence/p5_app_rel100_20261216/thor_linux_qemu_receipts.sdn`.

## 2026-12-19 Wave C1-A Closure
- Removed `@workaround` and `payload ?? []` from `_sffi_mir_operand_list_payload_req` in `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`, restoring strict `if val present = payload: return present` + `panic("required tuple payload slot {index} is absent")`.
- Added reproducer spec `test/01_unit/compiler/backend/mir_to_llvm_empty_operand_list_repro_spec.spl` (2/2 PASS) and prevention spec `test/01_unit/compiler/backend/mir_to_llvm_empty_operand_list_prevention_spec.spl` (2/2 PASS on Seed and Stage-2 `run`).
- Verified `SIMPLE_BINARY=/tmp/p1-boot-s2/stage2/aarch64-unknown-linux-gnu/simple sh scripts/check/check-native-aggregate-empty-option.shs` PASS (`compiler_sha256=d49786bf6ddd84545a3ca1f4467f0acb09c155fa3b179a853b0f0e1b899edb4f`, `probe_sha256=a37dd15ff2560fe766619380c590378b5d7bcdd5f91ce8e1aea0e0ff18a0487f`, `exit=0`, `one=1 empty=0`).
