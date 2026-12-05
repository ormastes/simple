# Bootstrap Debug(Spy) & Release Codegen/Linker Performance Analysis (`origin/release/1.0.0`)

**Date:** 2026-12-02
**Baseline:** `origin/release/1.0.0` (post-PR `#13518`)
**Scope:** Debug(spy) (`--profile=dev --debug --no-strip --xray` in P3a/P3b/P4a) and Release (`--profile=prod --release --strip`, LLVM + Cranelift, one-binary + dynlibs + Stage 4/5 tools in P4b).

---

## 1. Why P3a LLVM vs Cranelift Ran at Identical Pace (~406 vs ~407 `.o`) vs Where Release Diverges

1. **Equal-pace parity in P3a (`~406` vs `~407` `.o`) is frontend-bound inside file-worker unit children, not backend-bound.**
   - Observed in `src/compiler/80.driver/driver_build/native_file_worker_v1.spl:270-288` and live `stage2` P3a processes (`--file-worker=0/1` spawning `--hir-shard=0/1`): every file-worker unit child re-runs `load_sources` and the whole-inventory HIR walk (~450-550s fixed per unit child on the 4,207-module CLI unit), with adaptive batching capped at `NATIVE_FILE_WORKER_LOW_MEM_BATCH_MAX_V1 = 4` on `<= 24 GiB` hosts (`25165824` KiB) or `NATIVE_FILE_WORKER_ADAPTIVE_BATCH_MAX_V1 = 64` otherwise.
   - Because that fixed per-child frontend cost dominates per-module codegen in `--profile=dev --debug`, LLVM (`--backend llvm --xray`) and Cranelift (`--backend cranelift`) advance `.o` artifacts at nearly the exact same cadence.

2. **Where Release (`--profile=prod --release --strip`) diverges:**
   - **MIR optimization pipeline (`60.mir_opt`):** runs full module/function optimization passes (`_run_typed_function_pass_on_module` and `run_pass_on_module_checked` in `src/compiler/60.mir_opt/mir_opt/mod.spl`) instead of skipping passes in debug mode.
   - **LLVM IR & target optimization (`llvm_backend_tools.spl:185-191`):** `Debug`/`None_` passes `-Xclang -disable-llvm-passes`, whereas `Speed`/`Standard`/`Aggressive` omits it and runs the full LLVM IR pass pipeline per module.
   - **Cranelift optimization (`cranelift_codegen_adapter.spl:168-179`):** `cranelift_isa_opt_level_v2` steps from `0` (`None_`/`Debug`) to `2` (`Standard`/`Speed`/`Aggressive`).
   - **Final linking & stripping (`native_linking.spl:2529, 2570`):** adds `--strip-all` / `-Wl,--strip-all` plus full native symbol closure, entry-point C shim generation, and reverse-reference provider registration across all ~2,600+ user objects.

---

## 2. Concrete Performance Bugs Identified & Fixed

### Bug 1 — Full JSON Serialization Twice per Function per Pass in MIR Optimizer (`--profile=prod --release`)
- **File:** `src/compiler/60.mir_opt/mir_opt/mod.spl` (`run_pass_on_module_checked` ~L1893, `_run_typed_function_pass_on_module` ~L1982)
- **Bug:** Both loops executed `if serialize_mir_function(updated) != serialize_mir_function(orig_func): any_changed = true` unconditionally on **every** function of **every** pass—even after `any_changed` was already `true`, and even on functions unchanged by the pass. In `src/compiler/50.mir/mir_json.spl:555-611`, serialization also performed quadratic string appends (`json = "{json}..."`) and full recursive operand/block formatting.
- **Complexity:** `O(P * M * S^2)` string work across `P` passes, `M` functions, and function JSON size `S` (10-14 passes/module in release).
- **Fix:** Short-circuit once `any_changed` is `true`, and replace `serialize_mir_function` comparison with zero-allocation structural comparator `_mir_functions_equal_fast(orig_func, updated)`.

### Bug 2 — Quadratic `local_list_push_unique` in MIR-to-SSA Alloca Pass (Both Debug(Spy) & Release)
- **File:** `src/compiler/60.mir_opt/mir_opt/var_reassign_ssa.spl` (`ssa_cross_block_live_locals` L1528-1546, `ssa_reassigned_param_locals` L1548-1572, `ssa_alloca_transform_blocks` L2011-2015)
- **Bug:** While `ssa_param_local_ids` and `ssa_block_written_local_ids` already used `Dict<i64, bool>`, `ssa_cross_block_live_locals` rebuilt `used` via `ssa_collect_inst_operand_locals` -> `ssa_operand_push_local` -> `local_list_push_unique` (linear scan over `used`) per operand, and `result` via `local_list_push_unique`. `ssa_reassigned_param_locals` and the final `slotted` union also used `local_list_push_unique`.
- **Complexity:** `O(U^2)` per block / per function for large functions with hundreds/thousands of locals (common in compiler & stdlib modules).
- **Fix:** Collect raw block operand local IDs in `O(1)` (`_ssa_collect_raw_inst_operand_locals`, `_ssa_collect_raw_term_operand_locals`), deduplicate into `result` with a local `Dict<i64, bool>`, and use `Dict<i64, bool>` for `ssa_reassigned_param_locals` and `slotted`.

### Bug 3 — `O(N^2)` Text Array Insertion Sort with Full-Array Rebuild in Stage 4 Symbol Closure (Release / Stage 4-5 Linking)
- **File:** `src/compiler/70.backend/backend/stage4_symbol_closure.spl:3-17` (`stage4_sorted_text`)
- **Bug:** `stage4_sorted_text` rebuilt `var next: [text] = []` on every element of `values` via nested `for current in sorted:`.
- **Complexity:** `O(N^2)` array allocations and string comparisons across large `nm` symbol inventories during final binary/Stage 4-5 linking.
- **Fix:** Replaced with stable `O(N log N)` bottom-up iterative merge sort preserving exact `<` ordering.

### Bug 4 — `O(N^2)` Array Rebuild per Symbol in ELF Writer Remap Table
- **File:** `src/compiler/70.backend/linker/_ElfWriter/encoding.spl:491-504` (`build_sym_remap`)
- **Bug:** Inner loop `while m < remap.len():` copied the entire `remap` array on every symbol `k` just to set `remap[orig] = k + 1`.
- **Complexity:** `O(S^2)` for `S` symbols in emitted `.o` / linked ELF objects.
- **Fix:** Replaced with bounded `O(1)` in-place indexed update `if orig >= 0 and orig < remap.len(): remap[orig] = k + 1` (`O(S)` total).

### Bug 5 — Per-Instruction Enum Allocations, Repeated Env Lookups, Quadratic Param Scan & Token Splitting in LLVM Lowering (Debug(Spy) & Release)
- **File:** `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`
  1. `translate_instruction_at` (L1499-1646): allocated 7 temporary `MirInstKind` + `LocalId`/`SymbolId`/`MirType` objects (`Const`, `Aggregate`, `Copy`, `StoreGlobal`, `LoadGlobal`, `GlobalAddr`, `Call`) and called `_sffi_enum_discriminant(inst_kind)` 7 times on **every MIR instruction**.
  2. `translate_function_with_ir_handle_impl` (L1057-1074): nested `arg_i < body.arg_count` x `param_local_i < body.locals.len()` scan (`O(A * L)`).
  3. `llvm_first_duplicate_ssa_def` (L334-354): called `index_of(" = ")` plus `trimmed.split(" ")` (allocating an array of every whitespace token on the RHS of calls/aggregates) on every `%` IR line in the module.
  4. `llvm_emit_trace_path` (L365-369): invoked `rt_env_get("SIMPLE_EMIT_TRACE")` twice per function (`llvm_bootstrap_ssa_function` and `translate_function_with_ir_handle`).
- **Impact & Fix:**
  - Cached all 7 instruction discriminants lazily in `_llvm_ensure_inst_discs()` and computed `_sffi_enum_discriminant(inst_kind)` once per instruction.
  - Replaced nested param scan with single pass over `body.locals` bucketed by `Arg(index)`.
  - Replaced `index_of(" = ")` + full-line `split(" ")` with `trimmed.split(" = ")` (splitting only `lhs` if needed).
  - Memoized only a scalar tri-state `_llvm_trace_enabled_cached: i64` (`-1`/`0`/`1`) in `llvm_emit_trace_path()` so unset `SIMPLE_EMIT_TRACE` skips env lookups without retaining a heap `text` pointer across per-module `transient_scope_end()` (note: `SIMPLE_NATIVE_BUILD_ENTRY` was intentionally left dynamic because unit tests mutate it in-process).

### Bug 6 — `--xray` Per-Function Byte Formatting Overhead in Debug(Spy)
- **File:** `src/compiler/70.backend/backend/llvm_xray_semantic_rows.spl:6-31` (`llvm_xray_semantic_attachment_v1`)
- **Bug:** On every `xray_mode == 2` function, formatted `"i8 {byte}"` for every byte of both `identity` and `owner`, re-encoding the same module `owner` string on every function in the module.
- **Impact & Fix (updated for transient-scope safety):** Initial module-level `[text]` / `text` caches (`_xray_i8_literals`, `_xray_last_owner`, `_xray_last_owner_constants`) were allocated inside module #1's `transient_scope_begin()..transient_scope_end()` and freed at module #1 exit, causing `nil` metadata operands and worker SIGSEGV on module #2..N in multi-module `--xray` builds. Reverted `llvm_xray_semantic_attachment_v1` to be stateless and transient-scope-safe.

### Bug 7 — `O(I^2)` String Concatenation & `contains` in Native Entry Shim Generation
- **Files:**
  - `src/compiler/70.backend/backend/llvm_native_link_hosted_support.spl:245-343` (`compile_entry_point_c_with_receipt_v2`)
  - `src/compiler/70.backend/backend/simpleos_native_guards.spl:409-423` (`simpleos_module_init_caller_source_for_symbol`)
- **Bug:** Built `c_source` / `code` via `c_source = c_source + ...` and deduplicated `init_names` via `not init_names.contains(...)` across thousands of `__module_init_*` functions in large binaries.
- **Complexity:** `O(I^2)` string copies and `O(I^2)` dedup scans for `I` module initializers.
- **Fix:** Deduplicate `init_names` with `Dict<text, bool>` (`O(I)`) and accumulate source lines in `[text]` followed by `.join("")` (`O(I)`).

### Bug 8 — `O(P * U)` Reverse-Reference Publishing Cross-Product at Link Time
- **File:** `src/compiler/70.backend/backend/llvm_native_link_orchestrator.spl:755-759`
- **Bug:** Nested loop over `runtime_provider_inputs` (`P`, ~40 objects) x `user_objects` (`U`, ~2,600+ objects) executed ~104,000 calls to `llvm_native_link_orchestrator_publish_runtime_provider_v1(user_object, user_object, "runtime-link-input:{provider}:output:{output}")`, each interpolating strings and computing SHA-256 even though `subject` and `consumer` were both `user_object`.
- **Complexity:** `O(P * U)` SHA-256 hashes and reverse-reference receipt entries.
- **Fix:** Join `runtime_provider_inputs` once before the `user_objects` loop (`O(P + U)`).

### Bug 9 — Unconditional `[cranelift-direct]` Per-Function Stdout Logging & Per-Instruction Discriminant Allocations
- **File:** `src/compiler/70.backend/backend/cranelift_codegen_adapter.spl:62-66, 206-218, 279-295, 983-1001`
- **Bug:** Emitted `[cranelift-direct] declare ...` and `[cranelift-direct] compile ...` to stdout on every function of every AOT Cranelift module unconditionally, plus allocated `MirInstKind.Const` and `MirInstKind.Copy` per instruction in `cl_translate_instruction_with_promotion`.
- **Fix:** Gate `[cranelift-direct]` prints behind cached `_cl_direct_trace_enabled()` (`SIMPLE_CRANELIFT_TRACE=1` or `SIMPLE_COMPILER_TRACE=1`) and cache `_cl_const_disc` / `_cl_copy_disc` once via `_cl_ensure_inst_discs()`.

### Bug 10 — Unconditional `opt -O0` Subprocess Round-Trip in `LlvmBackend.compile_module` (`Debug`/`None_`)
- **File:** `src/compiler/70.backend/backend/llvm_backend.spl:294-309` (`LlvmBackend.compile_module`)
- **Bug:** `val opt_tool = find_opt(); if opt_tool.?` ran unconditionally even when `self.opt_level` was `OptimizationLevel.Debug` or `OptimizationLevel.None_`, probing `opt`, writing `.ll`, spawning `opt -O0 -S`, reading back `.ll`, and unlinking temp files on every module.
- **Fix:** Skip `find_opt()` and `self.optimize_ir(...)` completely when `self.opt_level == OptimizationLevel.None_ or self.opt_level == OptimizationLevel.Debug`, and check `opt_tool != ""`.

### Bug 11 — `O(S^2)` Insertion Sort & Repeated Rank Calls in Static ELF Linker and `.eh_frame_hdr`
- **Files:**
  - `src/compiler/70.backend/linker/elf/elf_static_link.spl:708-726` (`elf_sort_outs`)
  - `src/compiler/70.backend/linker/elf/eh_frame_hdr.spl:107-149` (`elf_build_eh_frame_hdr`)
- **Bug:** `elf_sort_outs` rebuilt `next: [ElfOutSec]` on every section and recomputed `elf_out_rank(...)` inside the inner loop (`O(S^2)`). `elf_build_eh_frame_hdr` rebuilt `entries` via `_eh_insert_sorted` whenever any FDE arrived out of PC order (`O(F^2)` worst case).
- **Fix:** Precompute section ranks once (`O(S)`) and sort via bottom-up merge sort (`O(S log S)`) in `elf_sort_outs`; track `needs_sort` during `.eh_frame` scan and sort once at the end via `O(F log F)` merge sort in `_eh_sort_entries`.
