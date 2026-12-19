# Difficult Rust Seed MIR Alias/Ownership TODOs Evidence (`lane-mir-alias`, 2026-12-19)

- **Lane:** Worker 1 (`lane-mir-alias`)
- **Worktree:** `C:\dev\wt\rel100-diff-mir-alias-20261219`
- **Branch:** `work/rel100-diff-mir-alias-20261219`
- **Base Commit SHA:** `66e4972d35ef1b7b9b4e29b8e6b3cbabc41efeb8`
- **Environment ID:** `windows_x86_64_msvc` / `windows_x86_64_seed_cargo`
- **Prebuilt Local Seed (`bin/simple.exe`):** `Simple Language v1.0.0-rc.1`, `build-commit: 1343b77bbaa783bb426683cbf50eb8654bed251d` (predates `@representation_boundary` in `src/lib/nogc_sync_mut/sffi/host_heap.spl` and `src/app/test_runner_new/test_runner_client.spl`)
- **Cargo:** `cargo 1.101.0-nightly (31d3246e0 2026-10-27)`

---

## Owned Code Changes

1. `src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs` (TODO `#1545`)
   - In `StoredArrayCopyPlanner::read_after`, stopped blindly skipping `stmt_may_exit(stmt, false)` when `past_exits == true` if the statement either defers code (`stmt_defers`) or reads `(r, src)` on a fall-through path that does not always exit (`stmt_non_exit_reads_or_defers` using `list_always_exits` / `stmt_always_exits`).
     - Fixes soundness gaps where `past_exits` skipped `if c: break else: seen = acc.items.len()`, `if c: { seen = acc.items.len(); if d: break }`, and `if c: { defer: ...; break }`.
     - Preserves linear cost on `run_packbreak` (`if i < 0: break`) and always-exiting branches (`if c: { val n = acc.items.len(); return n }`).
   - In `stmt_defers`, added `matches!(stmt, HirStmt::Defer { .. })` (previously only checked direct exprs and child stmt lists).
   - Added unit test module `exit_read_after_tests::non_exit_branch_read_and_defer_are_not_skipped_under_past_exits`.
   - **Core `#1545` limitation (explicit blocker):** `plan_stored_array_copies` returns only `(HashSet<usize>, HashMap<usize, Vec<Vec<usize>>>)` — HIR expression pointers where `lowering_expr.rs` unconditionally emits `rt_array_copy` at the store expression before `nx.items.push(j)` and before `if c: break`. True exit-edge-only copy (or runtime COW / undo-log / pure-condition hoisting) for `var nx = pack(acc.items, j); nx.items.push(j); if c: break; acc = nx` requires changes outside Worker 1 boundaries (`lowering_core.rs`, `lowering_stmt.rs`, or `src/compiler_rust/runtime/`).

2. `src/compiler_rust/compiler/src/mir/lower/array_move.rs` (TODO `#1125`)
   - Note: Most items listed in `todo_db.sdn:864` were already implemented in prior commits (`73e3d40eab3d`, `b05fedf9a5af`, `96d65cd58231`, `738a3a97df2b`, `59b765f84308`, `860fd1ad98a9`, `e0593fe2fb56`).
   - Extended `lambda_param_only_read` to close remaining typed-text borrow gaps without touching `lowering_core.rs` or `lowering_stmt.rs`:
     - Admitted `p` as a `TypeId::STRING` receiver of unshadowed `is_pure_string_scalar_method` and `is_fresh_text_method` (checking `fresh_text_method_runtime` and `rt_slice_text_bytes` shadow guards; `ANY` receivers remain strictly restricted to the existing tag-dispatching allowlist).
     - Admitted `p` (`ty == TypeId::STRING`) as an argument to a `TypeId::STRING`-receiver unshadowed pure scalar method or fresh-text method (e.g., `"abc".count(s)`, `"abc".replace("b", s)`, `"abc".replace(s, "z")`).
     - Admitted `p` in `args[0]` of unshadowed `rt_value_format_string`, matching `scan_pure_string_consumer`.
   - Added unit test module `fresh_text_lambda_borrow_tests` (`lambda_param_only_read_admits_typed_text_method_args_and_receivers`, `lambda_param_only_read_rejects_shadowed_and_untyped_receivers`).

---

## Verification Commands, Exit Codes, and Exact Results

### 1. Cargo type/compile check (PASS)
- Command: `cargo check -p simple-compiler --lib --tests` (in `src/compiler_rust`)
- Exit code: `0`
- Result: `Finished dev profile [unoptimized + debuginfo] target(s) in 2m 18s` (0 errors; pre-existing warnings only: 9 in `simple-compiler (lib)`, 42 in `simple-compiler (lib test)`).

### 2. Cargo link & execute unit/integration tests (PASS with `clang-cl`)
- **Env override used to bypass pre-existing MSVC `cl`/linker `/alternatename` conflict:** `$env:CC = "clang-cl"; $env:CFLAGS = "-Dstrdup=_strdup"`
  - Note: without `clang-cl`, default MSVC `cl` builds hit `lld-link: error: /alternatename: conflicts: rt_array_bytes_basis_ptr=spl_file_view_array_bytes_basis_ptr_default` (`src/runtime/runtime_file_view.c:107` vs `src/runtime/runtime_packed_span.c:66`).
- Command 1: `cargo test -p simple-compiler --lib -- mir::lower::stored_array_copy mir::lower::array_move mir::lower::tests` (in `src/compiler_rust`)
  - Exit code: `0`
  - Result: `test result: ok. 1084 passed; 0 failed; 2 ignored; 0 measured; 5072 filtered out; finished in 4.24s`
  - New tests verified PASS:
    - `mir::lower::array_move::fresh_text_lambda_borrow_tests::lambda_param_only_read_admits_typed_text_method_args_and_receivers ... ok`
    - `mir::lower::array_move::fresh_text_lambda_borrow_tests::lambda_param_only_read_rejects_shadowed_and_untyped_receivers ... ok`
    - `mir::lower::stored_array_copy::exit_read_after_tests::non_exit_branch_read_and_defer_are_not_skipped_under_past_exits ... ok`
- Command 2: `cargo test -p simple-compiler --test stored_array_arg_passed_twice --test stored_array_mut_push_aliasing -- --test-threads=1` (in `src/compiler_rust`)
  - Exit code: `0`
  - `stored_array_arg_passed_twice`: `test result: ok. 11 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.22s`
  - `stored_array_mut_push_aliasing`: `test result: ok. 10 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.23s`
  - Total integration: `21 passed; 0 failed`

### 3. Prebuilt seed `bin/simple.exe` checks (`build-commit: 1343b77bbaa783bb426683cbf50eb8654bed251d`)
- Command: `bin/simple.exe test test/01_unit/compiler/backend/value_struct_put_back_no_copy_jit_spec.spl` (`SIMPLE_LIB=src`)
  - Exit code: `1`
  - Result: `error: semantic: src/app/test_runner_new/test_runner_client.spl:9:1: unknown decorator @representation_boundary on function cli_arg_count`
- Command: `SIMPLE_EXECUTION_MODE=jit bin/simple.exe run test/fixtures/value_struct_put_back/builder_loop.spl`
  - Exit code: `0`
  - Output: `calls=16000 count=16000 len=16000 sum=127992000 loop_us=7047 capacity_growth=130944`
- Command: `SIMPLE_EXECUTION_MODE=jit bin/simple.exe run test/fixtures/value_struct_put_back/window_shapes.spl`
  - Exit code: `0`
  - Output: all 5 shapes (`ret`, `optret`, `self`, `nested`, `forread`) `small=2000,1999000,16256 large=8000,31996000,65408`
- Command: `SIMPLE_EXECUTION_MODE=jit bin/simple.exe run test/fixtures/value_struct_put_back/accumulator_shapes.spl`
  - Exit code: `0`
  - Output: all 5 shapes (`packpush`, `buflocal`, `locloop`, `sibling`, `packbreak`) `small=2000,1999000,16256 large=8000,31996000,65408`
- Command: `SIMPLE_EXECUTION_MODE=interpreter bin/simple.exe run test/fixtures/value_struct_put_back/accumulator_shapes.spl`
  - Exit code: `1`
  - Output: `error: semantic: test/fixtures/value_struct_put_back/accumulator_shapes.spl:9:1: unknown decorator @representation_boundary on function heap_alloc_count`

---

## Tracking v2 Receipt Recommendations

- **TODO `#1545`** (`stored_array_copy_exit_before_overwrite_shares_buffer_2026-12-17`): **keep_open**
  - `put_back_perf_specs`: `partial`, `executed_count: 0` (JIT fixtures `builder_loop`, `window_shapes`, and `accumulator_shapes` all linear exit `0` on prebuilt seed `1343b77bbaa`; full `simple.exe test` not run due to stale seed missing `@representation_boundary` and `rc.71` `test_db_lane_main.spl` issue).
  - `exit_edge_copy_fix`: `partial`, `executed_count: 22` (1 new unit test `non_exit_branch_read_and_defer_are_not_skipped_under_past_exits` + 21 integration tests in `stored_array_arg_passed_twice` 11/11 and `stored_array_mut_push_aliasing` 10/10 PASS under `clang-cl` in `windows_x86_64_seed_cargo`; core exit-taken `if c: break` aliasing still requires `lowering_core.rs`/`lowering_stmt.rs` or runtime COW).
  - Linked bug shard `stored_array_copy_exit_before_overwrite_shares_buffer_2026-12-17`: **keep_open**.
- **TODO `#1125`**: **keep_open**
  - `crit_todo1125_mir_lower_tests`: `pass`, `executed_count: 1084` (`mir::lower::stored_array_copy` + `mir::lower::array_move` + `mir::lower::tests`: `1084 passed; 0 failed; 2 ignored`, incl. both new `fresh_text_lambda_borrow_tests`, under `clang-cl` in `windows_x86_64_seed_cargo`).
  - `crit_todo1125_stage2_affix_counts`: still requires Stage-2 native LLVM rebuild and allocation counts (`test/04_smoke/native_simple_core_string_fresh_owner.spl`).
  - `crit_todo1125_fresh_text_specs` / `crit_todo1125_text_accum_spec`: not re-run on tip seed here (prebuilt `bin/simple.exe` predates `@representation_boundary` and `rc.71` `simple.exe test` hits `test_db_lane_main.spl`).

---

## Blockers Preventing Full Closure

1. **Core `#1545` exit-edge copy design boundary:** `plan_stored_array_copies` returns only unconditional store-expression copy sets; fixing `var nx = pack(acc.items, j); nx.items.push(j); if c: break; acc = nx` without O(N^2) regression on non-exiting loops requires changes in `lowering_core.rs`/`lowering_stmt.rs` (hoist/exit-edge undo) or `src/compiler_rust/runtime/` (COW).
2. **Stale prebuilt `bin/simple.exe` (`1343b77bbaa`) & `rc.71` `simple.exe test` bug:** Local seed cannot execute `test_runner_new` or `host_heap.spl` interpreter mode due to `@representation_boundary`; main repo `rc.71` hits `test_db_lane_main.spl: invalid operands for <=`.
3. **TODO `#1125` Stage-2 native LLVM criterion:** `crit_todo1125_stage2_affix_counts` requires a Stage-2 native LLVM build.
4. **Windows default MSVC `cl` `/alternatename` conflict (workaround verified):** Default `cl` fails linking `simple_runtime.dll` (`src/runtime/runtime_file_view.c:107` vs `src/runtime/runtime_packed_span.c:66`); bypassed cleanly via `$env:CC = "clang-cl"; $env:CFLAGS = "-Dstrdup=_strdup"`.
