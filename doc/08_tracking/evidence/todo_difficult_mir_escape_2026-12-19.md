# Difficult Rust Seed MIR Escape / Alias / Hoist TODOs Evidence (`lane-mir-escape`, 2026-12-19)

- **Lane:** Worker 2 (`lane-mir-escape`)
- **Worktree:** `C:\dev\wt\rel100-diff-mir-escape-20261219`
- **Branch:** `work/rel100-diff-mir-escape-20261219`
- **Base Commit SHA:** `8a6ba1693fa7f525254f52604e6cbcbc9a72aa7d`
- **Environment ID:** `windows_x86_64_seed_cargo`
- **Build Env Override:** `$env:CC = "clang-cl"; $env:CFLAGS = "-Dstrdup=_strdup"` (bypasses pre-existing MSVC `cl.exe` `/alternatename` conflict in `src/runtime/`)
- **Prebuilt `release/simple.exe test`:** Not run (per instructions: hits pre-existing `rc.71` `test_db_lane_main.spl: invalid operands for <=`).

---

## Owned Code Changes

1. `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`
   - **TODO `#1468` (Site-J escape-aware entry copy):**
     - Extended `compute_call_tree_read_only_params` and `leaf_expr_ok` (`HirExprKind::MethodCall`) to admit unique, non-excluded, non-trait, store-free immutable `self` methods (`Type.method`, `params[0].name == "self" && !params[0].is_mutable()`, no `mut` params).
     - Added `struct_param_reads_precede_side_effects` in `site_j_keeps_entry_copy` (using `CallTreeReadOnlyCtx { admitted: &empty }` to disable all user calls and `Index` writes in the prefix, plus `prefix_stmt_binds_only_scalars_from_param` to reject any non-primitive-scalar local bound from `param`): elides entry copy when every mention of `param` sits in a store-free, call-free prefix and `param` is never mentioned from the first non-leaf statement onward.
     - Preserved all existing soundness boundaries (`mut` sibling write before read, mid-body user call before read, non-scalar alias binding before side effect, return/capture/store escapes).
   - **TODO `#1001` (direct pass-through returned array parameter alias):**
     - Added `augment_direct_return_param_copies` (run when `self.block_array_release` is enabled, right after `plan_stored_array_copies` and before `compute_array_move_sites`): works around `stored_array_copy.rs`'s extra `Pat::Any` segment on returned-call result holders so `fn id(r: [i64]) -> [i64]: r; var b = id(a); b.push(1)` and branching `pick(flag, a, b)` copy the aliased argument at the call site when the holder (`!= arg_root`) or source is mutated in place.
     - Keeps read-only `val b = id(a); b.len()` and linear `h = hp(h, v)` copy-free.
   - Exposed `pub(super) struct CallTreeReadOnlyCtx`, `pub(super) fn leaf_stmt_ok`, `pub(super) fn leaf_expr_ok`, `pub(super) fn is_pure_primitive_scalar`, `pub(super) fn expr_mentions_local`, and `pub(super) fn stmt_mentions_local` for reuse by `lowering_stmt.rs`.

2. `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs`
   - **TODO `#1001` (unbound & returned scalar push chains):**
     - In `HirStmt::Expr` (both `typed_push_target` and generic `lower_expr` fallthrough) and `HirStmt::Return`, when `self.block_array_release` is enabled and the expression is a scalar-element array push chain (`array_move::pushed_chain_head`), sets `self.push_chain_copy_head` so `lower_push_receiver` emits a single `rt_array_copy` on the innermost `p.push(a)` result (so `q.push(2).push(3)` and `q.push(2).push(3).push(4)` leave `q.len() == 2`).
     - In `HirStmt::Expr`, frees the throwaway scalar push-chain copy via `rt_array_free` when `expr_stmt_tail_ty()` is `VOID` or a pure primitive scalar (never an array/`Any` tail), so discarded chains have `copies == frees == 1` and returned chains have `copies == 1, frees == 0`.
     - Leaves `r = r.push(i).push(i)` write-backs, `[text]`/`[[i64]]` chains, and non-JIT (`block_array_release == false`) lanes copy-free.
   - **TODO `#1545` (exit-before-overwrite pure-condition hoisting):**
     - Added `lower_loop_body` (wired into `HirStmt::While`, `HirStmt::Loop`, and `HirStmt::For` body lowering) with `hoistable_exit_window`, `is_pure_no_trap_holder_init`, `is_nx_only_no_trap_mutation`, `is_hoistable_exit_stmt`, `stmt_has_no_trap`, and `expr_has_no_trap`.
     - Hoists one or more consecutive pure early-exit guards (`if c: break`, `if c: continue`, or pure `if c: return expr` not mentioning `nx`) above a preceding `var nx = <pure no-trap init>; nx.items.push(..); ...` window.
     - On exit-taken paths the mutation never executes (`interp == 3 == JIT`); on non-exiting paths zero `rt_array_copy` calls are emitted.

3. `src/compiler_rust/compiler/tests/mir_escape_alias_hoist.rs` (new, 8 tests)
   - Tests `#1468` (immutable `self` methods, read-before-call, read-before-`mut`-sibling, plus negatives for `mut` sibling before read, call before read, non-scalar alias before call, return escape, closure escape).
   - Tests `#1001` (unbound depth-2/depth-3 push chains, returned push chain, `id(a)`/`b.push(1)`, read-only `id(a)`, branching `pick(flag, a, b)`, `a = id(a)` parity, linear `h = hp(h, i)` 0 copies).
   - Tests `#1545` (exit-taken `break`/`return`/`continue` `interp == 3 == JIT`, multi-exit, and 0 `rt_array_copy` non-exiting loop linearity).

4. `src/compiler_rust/compiler/src/mir/lower/tests/array_release_tests.rs`
   - Updated the two former `#1001` unbound-chain expectations in `bound_push_result_copies_exactly_when_the_copy_is_released`:
     - discarded `p.push(1).push(2); p.len()`: `0 -> 1` (with `frees == 1`, non-JIT `0`).
     - returned `p.push(1).push(2)`: asserted `(copies, frees) == (1, 0)` (non-JIT `0`).

---

## Verification Commands, Exit Codes, and Exact Results

Command (in `C:\dev\wt\rel100-diff-mir-escape-20261219\src\compiler_rust`):
```powershell
$env:CC = "clang-cl"; $env:CFLAGS = "-Dstrdup=_strdup"
cargo test -p simple-compiler --no-fail-fast --lib -- mir::lower::stored_array_copy mir::lower::array_move mir::lower::tests
cargo test -p simple-compiler --no-fail-fast --test mir_escape_alias_hoist --test site_j_leaf_narrowing --test site_j_enum_payload_leaf_elision --test jit_struct_call_tree_read_only --test value_struct_copy_paths --test stored_array_mut_push_aliasing --test stored_array_arg_passed_twice --test struct_param_copy_exit_free --test class_identity_kind_propagation --test for_loop_struct_copy_elision --test jit_dict_comprehension_and_leaf_match_elision --test returned_struct_free -- --test-threads=1
```

- **Lib unit tests exit code:** `0` (`LIB_RC=0`)
  - Result: `test result: ok. 1084 passed; 0 failed; 2 ignored; 0 measured; 5077 filtered out; finished in 3.12s`
- **Integration tests exit code:** `101` (`INT_RC=101`) — 11/12 binaries passed, 114 passed, 1 failed:
  - `class_identity_kind_propagation`: `31 passed; 1 failed` (`struct_param_copy_passed_to_a_copying_param_is_freed` at line 664: `left: 4, right: 2` — pre-existing Stage S5 `2343964e25b2` `stmt_temp_structs` frees `keep(m)`'s returned temporary `outer + inner` in `escapes_by_arg` alongside `m`'s entry copy; neither `keep` nor `escapes_by_arg` calls methods or hits read-before-side-effect elision).
  - `for_loop_struct_copy_elision`: `4 passed; 0 failed`
  - `jit_dict_comprehension_and_leaf_match_elision`: `4 passed; 0 failed`
  - `jit_struct_call_tree_read_only`: `4 passed; 0 failed`
  - `mir_escape_alias_hoist`: `8 passed; 0 failed`
  - `returned_struct_free`: `15 passed; 0 failed`
  - `site_j_enum_payload_leaf_elision`: `5 passed; 0 failed`
  - `site_j_leaf_narrowing`: `3 passed; 0 failed`
  - `stored_array_arg_passed_twice`: `11 passed; 0 failed`
  - `stored_array_mut_push_aliasing`: `10 passed; 0 failed`
  - `struct_param_copy_exit_free`: `11 passed; 0 failed`
  - `value_struct_copy_paths`: `8 passed; 0 failed`

---

## Tracking v2 Receipt Recommendations

- **TODO `#1468`** (`release_stage2_per_call_rss_slope_2026-12-14`): **keep_open** (`verification_pending` after Stage-2 rebuild)
  - `criterion_id`: `s1_w1_l1e_1468_seed_alloc_specs` (plus new Rust seed site-J escape unit/integration coverage)
  - `result`: `pass` (for Rust seed site-J escape-aware changes; `mir_escape_alias_hoist` 2/2 `#1468` tests + `site_j_leaf_narrowing` 3/3 + `site_j_enum_payload_leaf_elision` 5/5 + `jit_struct_call_tree_read_only` 4/4 + `struct_param_copy_exit_free` 11/11 = 25/25 PASS)
  - `executed_count`: `25`
  - `environment_id`: `windows_x86_64_seed_cargo`
  - `evidence_ref`: `doc/08_tracking/evidence/todo_difficult_mir_escape_2026-12-19.md`
  - Notes: Site-J immutable `self` call-tree and read-before-side-effect prefix elision are implemented and verified in Rust seed tests; Stage-2 rebuild `<= 2 KB/call` RSS slope measurement remains pending (and full lazy per-branch copy for recursive non-store-free `eval_expr` still needs broader escape analysis or frame-exit free).

- **TODO `#1001`**: **keep_open**
  - `criterion_id`: `jit_array_alias_parity_probe`
  - `result`: `partial` (high-impact safe subset fixed and PASS: unbound/returned scalar push chains `q.push(2).push(3)`, `p.push(2).push(3).push(4)`, `return q.push(2).push(3)`, direct pass-through `fn id(r) -> [i64]: r; var b = id(a); b.push(1)`, branching `pick(flag, a, b)`, linear `h = hp(h, i)` 0 copies; `mir_escape_alias_hoist` 4/4 `#1001` tests + `bound_push_result_copies_exactly_when_the_copy_is_released` PASS)
  - `executed_count`: `5`
  - `environment_id`: `windows_x86_64_seed_cargo`
  - `evidence_ref`: `doc/08_tracking/evidence/todo_difficult_mir_escape_2026-12-19.md`
  - Notes: Remaining `#1001` cases (`[text]` / nested element push chains, unbound push chain as a call argument inside `lowering_expr_method.rs`, `self.other = self.items.push(x)`, `m[0] = r.push(4)`, `global g = r.push(6)`, non-JIT AOT lanes without `block_array_release`) still require runtime RC/COW or broader ownership proofs.

- **TODO `#1545`** (`stored_array_copy_exit_before_overwrite_shares_buffer_2026-12-17`): **keep_open**
  - `criterion_id`: `exit_edge_copy_fix`
  - `result`: `partial` (pure-condition hoisting implemented and verified in `lower_loop_body`: exit-taken `break`, `return`, `continue`, and multi-exit windows match `interp == 3 == JIT` with 0 `rt_array_copy` calls on non-exiting loops; `mir_escape_alias_hoist` 2/2 `#1545` tests + `value_struct_copy_paths` 8/8 + `stored_array_arg_passed_twice` 11/11 + `stored_array_mut_push_aliasing` 10/10 = 31/31 PASS)
  - `executed_count`: `31`
  - `environment_id`: `windows_x86_64_seed_cargo`
  - `evidence_ref`: `doc/08_tracking/evidence/todo_difficult_mir_escape_2026-12-19.md`
  - Notes: General exit-taken cases where the exit condition reads `nx`, has side effects, has a multi-statement `then` block, or modifies a scalar read by the preceding push (`j = j + 1` between push and `if j == 2: break`) still require exit-edge undo/copy or runtime COW.

---

## Blockers Preventing Full Closure

1. **TODO `#1468`:** Stage-2 native rebuild and `<= 2 KB/call` RSS slope measurement have not been executed here; recursive non-store-free `eval_expr`/`exec_stmt` entry points still deep-copy because their call trees can mutate `ctx.env`/globals.
2. **TODO `#1001`:** `[text]`/nested-element push chains, call-argument push chains (outside `lowering_core.rs`/`lowering_stmt.rs`), field/index/global push-result stores, and non-JIT lanes without `block_array_release` still alias without runtime RC/COW.
3. **TODO `#1545`:** Non-pure/dependent exit conditions, multi-statement exit arms, and scalar-modifying statements between push and exit (e.g., `j = j + 1; if j == 2: break`) are not hoisted and still need exit-edge copy/undo or runtime COW.
4. **Pre-existing test expectation:** `class_identity_kind_propagation::struct_param_copy_passed_to_a_copying_param_is_freed` expects `2` frees for `escapes_by_arg` (`keep(m).length`), whereas Stage S5 (`2343964e25b2`) now frees both `m`'s entry copy and `keep(m)`'s returned temporary (`4` frees). Left untouched (outside our change scope).
5. **Pre-existing Windows `cl.exe` `/alternatename` conflict** (bypassed with `$env:CC = "clang-cl"; $env:CFLAGS = "-Dstrdup=_strdup"`) and `rc.71` `simple.exe test` issue (`test_db_lane_main.spl`).
