# Wave L Lane 1 Evidence — Flat Straight-Line Plain-Struct Refill Exit Frees (`2027-01-01`)

- **Bug ID:** `native_struct_refill_exit_frees_add_blocks_2026-12-31` (`P2`)
- **Transition:** `open -> verification_pending` (compiler MIR change; awaits post-fix Stage-2 LLVM rebuild for final Phase 2 closure)
- **Base commit:** `f974a56e84` (`origin/release/1.0.0`)
- **Modified source:** `src/compiler/50.mir/_MirLowering/struct_refill_v2.spl` (body-only edits to `emit_struct_refill_exit_frees_v2` and `emit_free_refill_own_v2`; zero public ABI / `compiler_mir` version bump)
- **Reproducer spec:** `test/01_unit/compiler/50.mir/struct_local_release_per_return_size_spec.spl` (restored `early returns add no block for each live local`)
- **Prevention spec:** `test/01_unit/compiler/mir/struct_refill_exit_free_flat_prevention_spec.spl`

## Root Cause & Repair

Previously:
- `emit_struct_refill_exit_frees_v2` emitted 7 basic blocks per planned refill slot per `Ret` block (`check`, `retchk`, `unscoped`, `scope`, `free`, `done`, plus 2 inside `emit_guarded_struct_free_v1`).
- `emit_free_refill_own_v2` emitted 6 basic blocks per plain refill overwrite (`unscoped`, `scope`, `do`, `done`, plus 2 inside `emit_guarded_struct_free_v1`).
- For 20 plain struct locals and 5 early returns (`big(20, 5)`), lowered MIR grew from `441` to `1,157` blocks, exceeding `mir_m6_drop_insertion_v1`'s 256-block limit so M6 skipped dropping the function's other values.

Repair in `src/compiler/50.mir/_MirLowering/struct_refill_v2.spl`:
- In `emit_struct_refill_exit_frees_v2`, partition exit-freeable slots into plain slots (`not is_dict and not is_deep`) and complex slots (`is_dict or is_deep`).
- For plain slots at each `Ret` block, emit all plain releases straight-line inside **one** shared `struct_refill_exit_free` block per `Ret`:
  1. `ok = Call rt_object_release_ok(scope)` (returns strictly `0` or `1`; `0` for `scope == 0` / uninitialized / non-heap / ended transient scope)
  2. When `keep_lid >= 0 and ret_local_id >= 0` (slot or holder may be returned): mask `ok = ok & Cast((keep_ptr != ret_ptr) -> i64)` (uses `BitAnd` so both zero-extended `0/1` and sign-extended `0/-1` booleans preserve `ok in {0, 1}`)
  3. `free_word = Mul(own_ptr, ok)` (`own_ptr = own & -8` on Cranelift `tags_structs`, `own` directly on LLVM)
  4. `free_ptr = Cast(free_word -> *i8)`
  5. `Call rt_free(free_ptr)` (`rt_free(NULL)` is a guaranteed no-op in `src/runtime/runtime_native.c:12464`)
- In `emit_free_refill_own_v2`, emit the same branchless straight-line release when `not is_deep`, keeping guarded branches only for `#deep` and `#dict` slots.

## Measured MIR Before vs After (`release_size` `big(N, R)` on `linux_x86_64`)

| N | R | Before blocks | After blocks | `struct_refill_exit_free` blocks | Plain exit release insts | Exit `rt_free` calls |
|---|---|---:|---:|---:|---:|---:|
| 2 | 0 | 45 | 24 | 1 | 8 (4/slot) | 2 |
| 2 | 4 | 114 | 41 | 5 | 40 (4/slot) | 10 |
| 6 | 0 | 133 | 68 | 1 | 24 (4/slot) | 6 |
| 6 | 4 | 314 | 85 | 5 | 120 (4/slot) | 30 |
| 20 | 0 | 441 | 222 | 1 | 80 (4/slot) | 20 |
| 20 | 5 | 1,157 | 243 | 6 | 480 (4/slot) | 120 |

Key invariants verified:
- `blocks(6, 4) - blocks(6, 0) == 85 - 68 == 17 == 41 - 24 == blocks(2, 4) - blocks(2, 0)` (zero basic blocks added per live local per early return).
- Exactly `4` MIR instructions per plain exit release on LLVM (`Call rt_object_release_ok`, `BinOp Mul`, `Cast -> *i8`, `Call rt_free`).
- `N=20, R=5` reduced from `1,157` blocks to `243` blocks (`< 256`), confirming `mir_m6_drop_insertion_v1` now executes on it (verified by `rt_num_box_rc_release` drops present in the lowered MIR).

## Verification Results (`2027-01-01`, `linux_x86_64`)

| Spec | Result |
|---|---|
| `test/01_unit/compiler/50.mir/struct_local_release_per_return_size_spec.spl` | PASS 3/3 |
| `test/01_unit/compiler/mir/struct_refill_exit_free_flat_prevention_spec.spl` (incl. native LLVM under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`) | PASS 3/3 |
| `test/01_unit/compiler/mir/native_struct_store_step2_repro_spec.spl` | PASS 6/6 |
| `test/01_unit/compiler/mir/native_struct_store_step2_prevention_spec.spl` | PASS 8/8 |
| `test/01_unit/compiler/mir/native_struct_store_step3_repro_spec.spl` | PASS 5/5 |
| `test/01_unit/compiler/mir/native_struct_store_step3_prevention_spec.spl` | PASS 5/5 |
| `test/01_unit/compiler/mir/native_struct_store_step4_repro_spec.spl` | PASS 4/4 |
| `test/01_unit/compiler/mir/native_struct_store_step4_prevention_spec.spl` | PASS 4/4 |
| `test/01_unit/compiler/mir/struct_local_release_modules_native_spec.spl` | PASS 1/1 |

Total: **39/39 examples PASS, 0 failures**.
