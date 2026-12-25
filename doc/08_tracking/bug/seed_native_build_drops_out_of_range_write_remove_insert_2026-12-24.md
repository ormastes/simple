# Seed, `native-build`: a write, `remove` or `insert` outside the array is dropped without an error

**Status:** open. **Severity:** P1 (silent loss of data). **Date:** 2026-12-24

The JIT and interpreter part is `seed_jit_drops_out_of_range_write_remove_insert_2026-12-23`, which has its own repair. This
row is what remains: programs that the seed compiles, Stage 2 included.

Measured on aarch64 Linux with a seed built from release 2d6841e1801, Cranelift, `[1, 2, 3]`:

| Line | Compiled program | Wanted |
| --- | --- | --- |
| `xs[3] = 9`, `xs[-4] = 9` | nothing written, exit 0 | stops: "array index out of bounds: index is 3 but length is 3" |
| `xs.remove(3)` | nothing removed | stops with the same text |
| `xs.remove(-1)` | nothing removed | stops with the same text |
| `xs.insert(4, 9)`, `xs.insert(-1, 7)` | nothing inserted | stops with the same text |

Stores at 3 to 39 in a `while` and in a `for` loop, into `u8`, `u32`, `u64`, `i32`, `i64`, `f64`, `text` and `bool` arrays: all
dropped, and the arrays declared before and after keep their values.

Not measured: LLVM.

## An inline store without a check

`xs.push(v)` in `while i < cap` on an array from `rt_array_new_with_cap(cap)` becomes a plain store at index `i`
(`loop_append_bound_proof`, `compile_inline_typed_words_store_known_data_at`). Nothing checks that `i` starts at 0 and grows
by 1. Measured on the JIT with `[u64]`, `cap = 4` and `i = i + 3`: two pushes give an array of length 4 with 5, 5, 114, 0, so the
length is wrong and elements were never written. By reading, a `cap` that grows in the body lets the store write behind the
buffer. Repair with the bounds step: take the proof only when `i` starts at 0, its last statement is `i = i + 1`, and `cap` does
not change.

## Repair

The native bounds step: compiled programs stop with the index message for all three and for reads outside the array. It
needs `rt_trap_index_oob` in the simple-os boot runtimes first, or no kernel image links. `tests/field_array_insert_jit.rs` pins
the unchanged array without the JIT flag, and changes with it.

## Partial repair log (2026-12-25)

- **Fixed (unchecked inline append store):** `loop_append_bound_proof` in
  `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs` and `lowering_stmt.rs` now accepts the
  `rt_typed_words_u{32,64}_store_known_data_at` + `rt_array_set_len_known` proof only when:
  1. The loop index is provably initialized to integer `0` along straight-line flow (`zero_int_locals`), cleared across
     control flow, `InlineAsm`, and loop bodies.
  2. The loop condition compares unsigned index `<` unsigned capacity, the loop body's last statement is `index = index + 1`
     (or `1 + index`), and no earlier statement in the body writes or rebinds `index`.
  3. The capacity local is not written or rebound before the loop (`forget_stale_capacity_sources`) or inside the body, and
     the array has not been mutated or escaped between `rt_array_new_with_cap(cap)` and the loop (`InlineAsm` also clears/rejects).
  4. `HirStmt::If`, `lower_if_expr`, and `lower_int_switch` save/restore `zero_int_locals` and `array_capacity_local_sources`
     across arms (and the expression forms clear both at merge); `lower_let_in_expr` invalidates its local; `lower_for_range`
     now delegates to `lower_loop_body`, which clears `zero_int_locals` and isolates `array_capacity_local_sources` across all
     loop forms so outer-loop facts cannot leak into nested loops.
- **Test:** `mir::lower::tests::branch_coverage::control::append_bound_proof_requires_zero_start_unit_last_increment_and_immutable_cap`
  (positive 0..cap loop + 9 rejected shapes: `nonzero_start`, `step_three`, `increment_before_push`,
  `cap_mutated_in_body`, `cap_mutated_before_loop`, `pushed_before_loop`, `index_modified_by_if`,
  `for_range_outer_loop_leaks_proof`, `if_expr_cross_arm_zero_init`).
- **Still open (blocked):** Enabling `rt_trap_index_oob` for AOT (`native-build`) writes, `remove`, `insert`, and reads
  cannot land in this PR because `src/os/**` is `phase1_frozen` (`simple-os` repo) and none of the SimpleOS boot runtimes
  (`src/os/kernel/arch/{arm32/runtime_array_shims.spl, riscv32/core_runtime.spl, riscv64/boot/freestanding_runtime.c, x86_32/core_runtime.spl}`)
  nor `src/runtime/simple_core/core_array_bounds.spl` / `src/runtime/runtime.c` define `rt_trap_index_oob` yet
  (it is already declared in `src/runtime/runtime.h:969` and defined in `src/runtime/runtime_native.c:15124`).
  In addition, `src/compiler_rust/compiler/src/codegen/codegen_instr_tests/calls.rs:1483`
  (`codegen_aot_inline_reader_does_not_call_the_jit_error_reporter`),
  `src/compiler_rust/compiler/tests/field_array_insert_jit.rs` (`out_of_range_field_array_insert_leaves_elements_unchanged`),
  and `src/runtime/test/rt_core_c_utf8_math_array_twin_parity_selfcheck.c:358-359` pin the pre-bounds-step behavior until
  `rt_trap_index_oob` lands in the boot/core runtimes and the release binary is rebuilt.
