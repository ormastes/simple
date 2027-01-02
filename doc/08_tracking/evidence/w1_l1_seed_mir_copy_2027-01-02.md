# Wave 1 Lane 1 — Rust Seed MIR Shared-List & For-Loop Inner-List Deep-Copy Evidence (2027-01-02)

- **Base commit**: `4778ce93e91da9ce94acda8d8ab36c081c08f515` (`origin/release/1.0.0`)
- **Source fix commit**: `1a189fbf7f303fb3035f429768709c4337e6fdfb`
- **Rebuilt release seed binary SHA-256**: `3b9365604f395a54c80ea74f0fd7b1fc8e27b58eaae7809ef7a6494e3217f89f` (`linux-x86_64`)

## Bugs Covered

1. **`seed_list_copy_shares_inner_lists_2026-12-31`** (`closed`)
   - Added `deep_array_copies` planning and `type_holds_copyable_aggregate` in `src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`, plus `Let` / field-store / `stored_array_copies` dispatch to depth-bounded outlined `copy_container_value_with_depth` in `lowering_stmt.rs` and `lowering_expr.rs`.
   - Keeps flat lists (`[i64]`, `[f64]`, `[u8]`, `[text]`), read-only aliases, and outer-only mutations (`a[0] = [9]`, `a.push([2])`) on 1-level `rt_array_copy`.
   - Hardened external-sink / non-local re-store deep checks, call-arg deep copies, `If`/fluent `Let` arms, and cleared `fresh_value_struct_regs` on entry to `lower_container_copy_helper`.

2. **`seed_module_variable_shares_assigned_list_2026-12-31`** (`closed`)
   - Added global-target planning (`decide_for_global`, `decide_struct_for_global`) and global-source copying (`array_global`, `struct_global`) across assigns, `dict.set`/`dict.insert`, and container/call stores in `stored_array_copy.rs`, plus holder-to-global escape detection.
   - Preserves zero-copy handoff when a uniquely owned local is dead after the global store.

3. **`seed_param_stored_in_two_fields_shares_list_2026-12-31`** (`closed`)
   - Added escaping-aggregate duplicate origin tracking (`escaping_agg_seen`) across `StructInit`, `Array`, `Tuple`, `Dict`, enum/wrapper constructors, conditional `If` slot leaves, bound-local returned aggregates, `dict.set`/`dict.insert` value-struct consumption, and loop-enclosed escaping `push` duplicates in `stored_array_copy.rs`, `lowering_expr_control.rs`, and `lowering_expr_method.rs`.
   - Keeps the first occurrence copy-free when unmutated and non-escaping read-only literals copy-free.

4. **`compiled_loop_element_shows_inner_list_write_2026-12-31`** (`in_progress` in `bugs_active` — Rust seed MIR half fixed & verified; pure-Simple MIR half open for Wave 3)
   - Fixed three gaps in Rust seed `for`-loop entry snapshot planning (`src/compiler_rust/compiler/src/mir/lower/call_writes.rs`, `array_move.rs`, `lowering_stmt.rs`):
     1. Extended `call_leaves_alone` builtin-container fast path to respect `(ty, true)` watched inner containers on mutating container methods (`push`, `pop`, `set`, etc.) while keeping read-only and non-mutating transforms (`len`, `map`, etc.) harmless; added `(list_ty, true)` to `watched` when `element_ty` holds a mutable container.
     2. Fixed `expr_may_change_place` and projection peeling (`peel_transparent_projection`, `peel_slot_access`, `is_indexed_element_of_place`, `expr_contains_index`, `target_writes_aliased_field_owner`, `target_writes_inner_container`) to handle indexed element projections (`rows[1].push(5)`, `ps[0].data.push(5)`), transparent tuple/unwrap projections (`rt_tuple_get`, `rt_unwrap_or_*`, `rt_enum_payload`, `.unwrap`/`.unwrap_or`/`.unwrap_or_else`, e.g. `pairs[1].1.push(5)`), container slot accessors (`.first()`, `.last()`, `.get()`, e.g. `rows.last().push(5)`, `rows.first().unwrap().push(6)`), and side-effecting target sub-expressions in `HirStmt::Assign` (`out[rows[1].pop()] = 42`).
     3. Added `stmts_may_write_inner_container` in `array_move.rs` and `snapshot_deep_elements` dispatch in `lowering_stmt.rs` to invoke `copy_container_value_with_depth(collection_reg, list_ty, None)` (with `rt_array_free` on loop exit and early returns) only when the loop body may mutate an inner container of an element. Read-only loops stay zero-copy; outer-only writes (`rows[1] = [9, 8]`, `rows.push([9])`) stay on shallow `rt_array_copy`; scalar-only element field writes (`ps[0].n = 9`) stay on `rt_array_copy` + `emit_snapshot_struct_elements`.
   - Remaining work: pure-Simple native (`src/compiler/50.mir/_MirLoweringStmts/control_flow_loops_v1.spl` `snapshot_for_array_collection_v1`) still fails on `loop_row_changed_in_body.spl` and remains open for the Wave 3 pure-Simple MIR lane.

## Verification Results

### Rust Unit Tests (`cargo test -j 2 --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib ...`)
- `mir::lower::tests::for_entry_snapshot_tests`: **37/37 PASS** (including `for_loop_inner_list_writes_deep_snapshot_only_when_needed` covering all 10 deep-snapshot shapes — including tuple `.1.push`, `.last().push`, `.first().unwrap().push`, and target-side `out[rows[1].pop()] = 42` — plus 4 shallow/zero-copy control shapes on both JIT and hosted native)
- `mir::lower::tests::stored_array_copy_tests::seed_`: **4/4 PASS**
- `mir::lower::tests::array_release_tests`: **87/87 PASS**

### Repro Fixtures on Rebuilt Release Seed (`3b936560...`)
- `test/fixtures/repro/seed_shared_list/inner_list_after_copy.spl`: interpreter `1 2`, strict JIT (`SIMPLE_JIT_STRICT=1 SIMPLE_ARRAY_FREE_QUARANTINE=1`) `1 2`, native (`MALLOC_PERTURB_=165`) `1 2`
- `test/fixtures/repro/seed_shared_list/module_variable_gets_list.spl`: interpreter `2 3`, strict JIT `2 3`, native `2 3`
- `test/fixtures/repro/seed_shared_list/param_in_two_fields.spl`: interpreter `2 1`, strict JIT `2 1`, native `2 1`
- `test/fixtures/repro/seed_shared_list/loop_row_changed_in_body.spl`: interpreter `1\n1`, strict JIT (`quarantined=1`, 0 UAF) `1\n1`, native `1\n1`
- `test/fixtures/repro/seed_shared_list/loop_record_list_changed_in_body.spl`: interpreter `1`, strict JIT (`quarantined=1`, 0 UAF) `1`, native `1`

### SSpec Repro & Prevention Suites (Both Interpreter Runner & Direct JIT Runner, Each Executing Strict JIT + Seed Native + Interpreter Sub-Probes)
- `test/01_unit/compiler/mir/seed_list_copy_shares_inner_lists_repro_spec.spl`: **3/3 PASS** (interp & JIT)
- `test/01_unit/compiler/mir/seed_list_copy_shares_inner_lists_prevention_spec.spl`: **3/3 PASS** (interp & JIT)
- `test/01_unit/compiler/mir/seed_module_variable_shares_assigned_list_repro_spec.spl`: **3/3 PASS** (interp & JIT)
- `test/01_unit/compiler/mir/seed_module_variable_shares_assigned_list_prevention_spec.spl`: **3/3 PASS** (interp & JIT)
- `test/01_unit/compiler/mir/seed_param_stored_in_two_fields_shares_list_repro_spec.spl`: **3/3 PASS** (interp & JIT)
- `test/01_unit/compiler/mir/seed_param_stored_in_two_fields_shares_list_prevention_spec.spl`: **3/3 PASS** (interp & JIT)
- `test/01_unit/compiler/mir/compiled_loop_element_shows_inner_list_write_repro_spec.spl`: **4/4 PASS** (interp & JIT)
- `test/01_unit/compiler/mir/compiled_loop_element_shows_inner_list_write_prevention_spec.spl`: **3/3 PASS** (interp & JIT; covers A–I including tuple `.1.push`, `.last()`/`.first().unwrap().push`, and target-side `out[rows[1].pop()] = 42`)
- Sibling P1 regression check `test/01_unit/compiler/50.mir/for_loop_alias_second_holder_{repro,prevention}_spec.spl`: **2/2 PASS**, **2/2 PASS** (interp & JIT)
