# Native: `fold` with a list accumulator keeps more memory than a loop

Status: fixed (2026-12-27, Wave 4I). Severity: P3.
Found in review 157, native LLVM, linux aarch64: 200,000 folds that build a list
of three texts with `a + [x + "!"]` peak at 209 MB; the same loop written by hand
peaks at 80 MB. Before the fold repair the program crashed, so there is no older
value to compare with. Text accumulators: 68 MB, by hand 47 MB.

## Fix (2026-12-27, Wave 4I)

- `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`:
  - `lower_fold_step_in_place_v1` extends a fresh-start generic array accumulator in place via `rt_array_push` for `a + [elems]` and conditional `if cond: a + [elems] else: a` (eliminating per-step singleton allocation and `rt_array_concat`), and frees replaced intermediate accumulators with a guarded `rt_array_free` for fresh-start `a + rhs`.
  - `lower_array_fold` preserves `Const(Str)` for plain string-literal starts so `text_accum_release_v1` can reclaim intermediate text prefixes.
- `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`:
  - Admits pure fresh-start `fold` array return leaves and local bindings for buffer-only `rt_array_free` on scope exit.
- `src/compiler/50.mir/array_move/text_accum_release_v1.spl`:
  - Stops escape reachability in `tar_site_reachable` at unconditional literal re-initializations (`resets`) that precede any release site in the block, enabling `rt_string_free` inside looped `xs.fold("", \a, x: a + x)`.
- Measured on `linux_x86_64` (200,000 iterations):
  - List fold `a + [x + "!"]`: `184,656 KB` -> `29,320 KB` (hand loop `29,244 KB`).
  - Text fold `a + x`: `28,524 KB` -> `11,952 KB` (hand loop `12,096 KB`).
- Specs: `test/01_unit/compiler/mir/native_fold_list_accumulator_memory_repro_spec.spl`, `test/01_unit/compiler/mir/native_fold_list_accumulator_memory_prevention_spec.spl`.
