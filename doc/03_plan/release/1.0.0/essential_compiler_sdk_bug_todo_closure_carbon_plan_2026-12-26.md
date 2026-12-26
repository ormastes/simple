# Carbon Parallel Essential Compiler & SDK Bug/TODO Closure Plan (2026-12-26)

- **Target Branch:** `release/1.0.0`
- **Baseline SHA:** `c9e2abf1cefb7eae7d29f2fd3d587c2c84c319b7` (`c9e2abf1ce`)
- **Date:** `2026-12-26`
- **Scope:** Essential (`P0`/`P1`) Compiler, SDK (`cli`, `lsp`, `mcp`, `spm`, `runtime`, `core_lib`, `stdlib`), and Shared (Compiler+SDK) bugs and TODOs tracked in `doc/08_tracking/bug/db/*.sdn` and `doc/08_tracking/todo/todo_db.sdn`.
- **Companion Plans:**
  - [x86_64_linux_bootstrap_sdk_compiler_lib_carbon_plan_2026-12-25.md](x86_64_linux_bootstrap_sdk_compiler_lib_carbon_plan_2026-12-25.md)
  - [windows_only_bug_todo_closure_carbon_plan_2026-12-26.md](windows_only_bug_todo_closure_carbon_plan_2026-12-26.md)
  - [jit_and_cache_carbon_plan_2026-12-26.md](jit_and_cache_carbon_plan_2026-12-26.md)
  - [lsp_command_compiles_server_from_source_2026-12-24.md](../../../08_tracking/bug/lsp_command_compiles_server_from_source_2026-12-24.md) (upstream `#20508` fixed in PR `#21168`, `573b7a65d8`)

---

## 1. Audited Scope & Honest Effort Summary

Counts computed directly from `doc/08_tracking/bug/db/*.sdn` and `doc/08_tracking/todo/todo_db.sdn` at `c9e2abf1ce` (excluding already `closed`/`fixed`/`verified`/`completed`/`obsolete` rows). Effort honors Tracking v2 §10: DB `unknown` entries stay `unknown` rather than fabricated placeholders.

### Active Essential Bugs (`open`/`in_progress`, excl. `verification_pending` & `blocked`)

| Domain | Active Total | Essential (`P0`/`P1`) | `P2`/`P3` Active | `verification_pending` (`P0`/`P1`) | `blocked` | DB Effort Recorded |
|---|---:|---:|---:|---:|---:|---|
| Compiler | `189` | **`75`** (`1` P0, `74` P1) | `114` | `110` (`0` P0, `63` P1) | `2` | `1/75` est (`unknown` for rest) |
| SDK | `35` | **`6`** (`0` P0, `6` P1) | `29` | `42` (`0` P0, `15` P1) | `0` | `0/6` est (`unknown` for rest) |
| Shared (Compiler+SDK) | `11` | **`2`** (`0` P0, `2` P1) | `9` | `8` (`2` P0, `4` P1) | `0` | `0/2` est (`unknown` for rest) |
| **Total Bugs** | **`235`** | **`83`** (`1` P0, `82` P1) | `152` | **`160`** (`2` P0, `82` P1) | `2` | `1/83` est (`unknown` for rest) |

### Active Essential TODOs (`open`/`in_progress`, excl. `verification_pending` & `blocked`)

| Domain | Active Total | Essential (`P0`/`P1`) | P1 Seq Effort (low / likely / high) | All Active Seq Effort (low / likely / high) | `verification_pending` (`P0`/`P1`) | `blocked` |
|---|---:|---:|---|---|---:|---:|
| Compiler | `166` | **`44`** (`43` est, `1` unk) | `71.6h / 137.8h / 256.5h` | `246.5h / 464.2h / 843.5h` (`7` unk) | `28` (`1` P0, `7` P1) | `1` |
| SDK | `82` | **`42`** (`33` est, `9` unk) | `35.0h / 65.0h / 114.5h` | `85.2h / 159.5h / 286.0h` (`14` unk) | `11` (`0` P0, `3` P1) | `1` |
| Shared (Compiler+SDK) | `16` | **`6`** (`6` est, `0` unk) | `9.2h / 17.5h / 32.5h` | `21.8h / 42.2h / 80.0h` (`0` unk) | `8` (`0` P0, `2` P1) | `0` |
| **Total TODOs** | **`264`** | **`92`** (`82` est, `10` unk) | **`115.8h / 220.2h / 403.5h`** | `353.6h / 666.0h / 1209.5h` (`21` unk) | **`47`** (`1` P0, `12` P1) | `2` |

**Combined Essential Queue (`P0`/`P1` active):** **`175` items** (`83` bugs + `92` TODOs), plus **`97` `verification_pending` `P0`/`P1` items** (`84` bugs + `13` TODOs) awaiting post-P3/P4 binary verification.

**Parallel Fleet Wall-Clock Planning Estimate (9 concurrent Gemini Carbon agents):**
- Essential active bugs (`83`, DB effort mostly `unknown`): **~5–10h wall-clock** (~40–90h sequential, empirical ~20–45 min/bug including fix + spec + `136/136` gates).
- Essential active TODOs (`92`, `220.2h` likely DB sequential + `10` unknown): **~25–45h wall-clock** (factoring parallel overlap, dependency serialization, and review).
- Post-P3/P4 `verification_pending` P0/P1 sweep: **~4–8h wall-clock** once Phase 3/4 binaries land.
- **Total Essential Close Window:** **~30–55h wall-clock** for active items (**~34–63h** including the VP verification sweep).

---

## 2. Wave 0–5 Parallel Lane Execution Matrix (9-Agent Carbon Fleet)

| Lane | Wave | Scope (Component Clusters) | Essential Bugs | Essential TODOs | Est. TODO Likely (seq) | Wall-Clock Target | Gate / Dependency |
|---|---|---|---:|---:|---:|---|---|
| `E0-P0` | `0` | Sole active P0 bug (`compiler.codegen`) + prep for VP P0 closure | `1` | `0` | `-` | 1–2h | Immediate (unlocks release gate) |
| `E0-LSP-RC` | `0` | Publish next Compiler + Tools/SDK RC after `#21168` (`573b7a65d8`), retest & land `ormastes/simple.nvim#14` | `0` | `0` | `-` | 1–2h | User approval required for RC tag |
| `E0-HYGIENE` | `0` | Bump `compiler_interp` `1.8.0 -> 1.9.0` (`#21152` follow-up), keep `0 NEW unwired` (`#21144`), GH Actions zombie sweep | `0` | `0` | `-` | 0.5–1h | Immediate |
| `E1-SEED` | `1` | `compiler.seed`, `toolchain.bootstrap_seed`, `compiler_seed`, `compiler.seed.hir_lowering` | `36` | `5` | `15.0h` | 6–10h (W1) | Runs in parallel with `E1-HIR-FE` |
| `E1-HIR-FE` | `1` | `compiler.hir`, `compiler.frontend`, `type_infer`, `compiler.semantic`, `compiler` | `8` | `7` | `11.5h` | 6–10h (W1) | Respects active Phase 3 cut lock |
| `E2-MIR` | `2` | `compiler.mir`, `mir`, `compiler_mir` | `18` | `2` | `5.0h` | 6–10h (W2) | After Wave 1 high-risk overlap |
| `E2-BACKEND` | `2` | `compiler.backend`, `compiler.codegen` (P1), `linker.elf` | `4` | `6` | `7.5h` | 6–10h (W2) | Runs in parallel with `E2-MIR` |
| `E2-RUNTIME` | `2` | `runtime`, `runtime.abi_sffi`, `runtime.memory`, `loader` | `1` | `11` | `26.5h` | 6–10h (W2) | Runs in parallel with `E2-MIR` |
| `E3-UNCLS` | `3` | Classify (`component_id`, `applicability`, `confidence=reviewed`) & fix unclassified essential P1 bugs | `13` | `0` | `-` | 10–18h (W3) | No edits to frozen dirs without owner trailer |
| `E3-DRIVER` | `3` | `compiler.driver`, `toolchain.build_runner` | `0` | `13` | `46.8h` | 10–18h (W3) | Default `file -> obj` build mode |
| `E3-OPT-JIT` | `3` | `compiler.optimization`, `jit`, `jit.cranelift` | `0` | `12` | `63.0h` | 10–18h (W3) | Coordinate with `jit_and_cache_carbon_plan_2026-12-26.md` |
| `E4-TOOLCHAIN` | `4` | `toolchain`, `toolchain.packaging`, `toolchain.cli`, `toolchain.debugger`, `testing.sspec`, `infrastructure.ci` | `0` | `19` | `30.5h` | 8–15h (W4) | Single-writer `carbon_lib_packs.sdn` |
| `E4-MCP-LSP` | `4` | `developer_tools.mcp`, `toolchain.lsp` (`simple-lsp` RC smoke) | `0` | `5` | `2.5h` | 8–15h (W4) | Requires `E0-LSP-RC` for final handshake |
| `E4-CORELIB` | `4` | `core_lib`, `core_lib.io`, `core_lib.ftp`, `core_lib.crypto`, `core_lib.database` | `2` | `12` | `12.0h` | 8–15h (W4) | Keep `carbon_lib_packs.sdn` versioned |
| `E5-VP-CLOSE` | `5` | Verify & close all `verification_pending` P0/P1 Compiler & SDK bugs/TODOs with v2 §9 receipts | `0` | `0` | `-` | 4–8h (W5) | Requires Phase 3/4 binaries |
| `E5-TODO-SYNC` | `5` | Single-writer `todo_db.sdn` + `carbon_lib_packs.sdn` consolidation & single-`.csm` reseals | `0` | `0` | `-` | 1–2h (W5) | One writer at a time (0 duplicate `.csm`) |

---

## 3. Operational Rules, Speed Discipline & Closure Gates

1. **Parallel Isolation (max 9 agents):** One isolated git worktree per agent (`/home/yoon/dev/pr-fix-<id>`); never edit `/home/yoon/dev/simple` directly. Never use shell `rm` with variables/wildcards, `git add -A`, `git clean`, or `git stash`.
2. **Local Speed Rules (measured 2026-12-26):**
   - Check live PR state **before** creating a worktree (short-circuits merged PRs in `<5–15s`).
   - Always pass `--no-session-daemon` to `simple test` (prevents orphaned `light_daemon.spl` daemons).
   - Use `git grep` instead of `grep -rn` (~20s -> ~1s).
   - Run `run-gate-tier.shs --tier local --jobs 6` (`64–90s` on 20-core host); skip redundant standalone `check-sdn-crc32-sealed.shs` beforehand (`local-sdn-crc32-sealed` already runs inside `run-gate-tier.shs`).
3. **GH Actions Queue Hygiene:** `PR Zombie Run Sweeper` uses `cancel-in-progress: true`, so rapid merges cancel its own sweeps. Run periodic local zombie cancellation for stale queued `pull_request` runs belonging to closed/merged branches so live gate-logic PRs (which must wait for GH `Required Gates` `SUCCESS`) do not starve.
4. **Single-Writer Shared Tables:** `doc/08_tracking/todo/todo_db.sdn`, `config/build/carbon_lib_packs.sdn`, and `config/check/must_check_gates.sdn` must have **exactly ONE `.csm` sidecar** per `.sdn` file. Feature lanes emit receipts; `E5-TODO-SYNC` consolidates and reseals via `scripts/check/reseal-sdn-crc32.shs`.
5. **Frozen & Protected Boundaries:** Never forge `Allow-Frozen-Legacy-Update`. Never edit protected P3/P4 bootstrap scripts without explicit user approval. Never cut/publish GitHub release tags without explicit user approval. Gate-logic PRs (`must_check_gates.sdn` / `.github/workflows/`) must wait for their own GitHub required check `SUCCESS` before merging.
6. **Tracking v2 §9 Closure Gate:** Move fixed bugs/TODOs to `verification_pending` first once code + focused unit specs + independent Carbon review (`0 P0, 0 P1`) pass. Move to `closed` **only** with `confidence=reviewed`, non-`unknown` `applicability`, `review_ref`, `root_owner_ref`, passing receipts (`source_sha`, `evidence_ref`, `executed_count > 0`), and `check-bug-close-evidence.shs` (2 distinct existing `*_spec.spl` paths).
7. **Exact-Head Merge Discipline:** Check live PR state + head SHA in one command, merge in a separate command via `gh pr merge <n> -R ormastes/simple --admin --merge --match-head-commit <sha>`, delete remote branch only after `MERGED`, and remove the temporary worktree cleanly.
8. **Resource Guards:** Halt heavy builds if free disk `< 70 GB` or available RAM `< 30 GB`. Never kill active bootstrap services (`c21f-p3n4-c21f.service`).

---

## Appendix A — Active Essential Compiler & SDK Bugs (`83` items)

| Lane | Sev | Status | Component | Applicability | Domain | Bug ID | Title |
|---|---|---|---|---|---|---|---|
| `E0-P0` | `P0` | `open` | `compiler.codegen` | `common` | `compiler` | `seed_llvm_imported_return_type_lost_2026-12-25` | Seed LLVM: the result type of an imported function is lost, so f64, f32 and u64 results comput… |
| `E1-HIR-FE` | `P1` | `open` | `compiler` | `configuration_specific` | `compiler+sdk` | `mcp_native_source_form_gaps_2026_10_11` | MCP native StructLit extend aggregate map and float conversion gaps |
| `E1-HIR-FE` | `P1` | `open` | `compiler` | `common` | `compiler` | `nil_as_int_does_not_stop_in_compiled_lanes_2026-12-25` | nil behind an unannotated parameter cast to an integer does not stop in the JIT and native lan… |
| `E1-HIR-FE` | `P1` | `open` | `compiler.frontend` | `common` | `compiler` | `enum_bare_name_collision_registry_2026-08-01` | Deterministic lookup landed: #6183 (8c7d63e2c36) current-module-first enum lookup in pure-Simp… |
| `E1-HIR-FE` | `P1` | `open` | `compiler.hir` | `common` | `compiler` | `native_first_of_named_array_stops_before_optional_place_2026-12-24` | Native: val v = xs.first() stops on an empty array although v goes to an optional place |
| `E1-HIR-FE` | `P1` | `open` | `compiler.hir` | `common` | `compiler` | `native_own_function_loses_to_conversion_name_2026-12-26` | Native: a program's own function named float, int, text, f64, i64 or str is ignored for the co… |
| `E1-HIR-FE` | `P1` | `open` | `compiler.hir` | `common` | `compiler` | `placeholder_callback_argument_drops_later_default_2026-12-24` | Self-hosted native: a call with a '_1' callback loses the default of a later parameter |
| `E1-HIR-FE` | `P1` | `open` | `compiler.hir` | `configuration_specific` | `compiler` | `selfhosted_generic_optional_loses_integer_width_2026-12-25` | Integer out of an optional of a type parameter: no wrap and a signed shift |
| `E1-HIR-FE` | `P1` | `open` | `type_infer` | `common` | `compiler` | `option_into_plain_place_accepted_silently_2026-12-24` | An optional value goes into a plain place without a report |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `entry_file_reexported_name_not_visible_to_own_calls_2026-12-24` | Seed: the entry file cannot call a name that it re-exports; older seeds called the wrong funct… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `interp_module_call_takes_same_named_function_of_another_module_2026-12-25` | Seed interpreter: helper.bump(n) calls the bump of another imported module, or the own functio… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `min_max_function_loses_unsigned_type_2026-12-25` | max(a, b) of two u64 values gives a signed result in the seed: -1 in the JIT and in native pro… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_accessor_on_a_slice_expression_does_not_stop_2026-12-25` | Seed: first() directly on an empty slice gives the word of nil in an untested binding instead… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `configuration_specific` | `compiler` | `seed_advice_of_other_module_skipped_and_denial_ignored_2026-12-24` | Seed: advice of another module is skipped by the interpreter, and a denial is ignored by the J… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_any_cast_to_f64_accepts_text_and_nil_2026-12-25` | Seed: v as f64 with a text or nil behind any does not stop |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_built_simple_core_rt_exit_calls_itself_2026-12-25` | rt_exit in a simple-core archive built by the Rust seed calls itself |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `configuration_specific` | `compiler` | `seed_closure_runs_names_of_the_module_that_calls_it_2026-12-24` | Seed interpreter: a closure uses the functions, imports and variables of the module that calls… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_enum_as_int_wrong_in_both_lanes_2026-12-25` | Seed: an enum value cast to an integer is 0 in the interpreter and an address in the JIT |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `configuration_specific` | `compiler` | `seed_example_body_reads_same_named_list_of_import_2026-12-26` | Seed interpreter: an example body reads the list of the same name in an imported module |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_jit_any_into_f64_scalar_reads_zero_2026-12-25` | Seed JIT: a value behind any reads as 0.0 when it goes into an f64 or f32 variable, argument,… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_jit_char_as_int_gives_address_2026-12-25` | Seed JIT: a char value cast to an integer gives a heap address |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_jit_char_result_and_conversions_wrong_2026-12-25` | Seed JIT: a function that returns char crashes, and a char made from a number prints garbage |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `configuration_specific` | `compiler` | `seed_jit_empty_u8_array_pop_returns_nil_word_2026-12-23` | Seed JIT: pop, first or last on an empty array gives a silent value |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_jit_module_call_ignores_argument_names_and_defaults_2026-12-25` | Seed JIT and native: a call through the name of a module ignores argument names and passes gar… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_jit_module_scalar_struct_never_copied_2026-12-25` | Seed JIT: a module variable set from a plain struct literal is never copied, and reads shifted… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_jit_mut_ref_field_from_itself_lost_2026-12-25` | seed JIT: a list field made from itself through a &mut parameter is lost |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_jit_mut_reference_lost_through_function_value_2026-12-25` | Seed JIT: a &mut parameter is not written back when the function is called through a value |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_mut_reference_lost_through_trait_object_2026-12-25` | Seed JIT and native: a &mut parameter is not written back when the method is called through a… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_native_imported_untyped_val_read_as_any_2026-12-25` | Seed native: an imported val without a declared type, set by a call, is read as a tagged word |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_native_module_initializers_run_twice_2026-12-25` | Native programs linked by the Rust seed run every module initializer twice, and in name order |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_native_struct_copy_lost_when_type_not_imported_2026-12-25` | Seed native build: copying a struct whose type the file does not import shares it, so a write… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_returned_struct_field_is_not_copied_2026-12-25` | Seed JIT and native build: a function that returns a struct field or list element directly han… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `configuration_specific` | `compiler` | `seed_same_named_module_lists_share_a_push_2026-12-24` | Seed interpreter: push on a module list changes the list of the same name in another module |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_struct_in_list_tuple_or_optional_is_not_copied_2026-12-25` | Seed JIT and native build: a struct put into a list literal, tuple or Some(..), or taken out o… |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `seed_unwrap_of_array_accessor_reads_user_enum_payload_2026-12-25` | seed native code: pop().unwrap() on a list of a user enum gives the payload of the element |
| `E1-SEED` | `P1` | `open` | `compiler.seed` | `common` | `compiler` | `text_cast_to_int_differs_by_lane_2026-12-25` | text as an integer gives another answer in every lane |
| `E1-SEED` | `P1` | `open` | `compiler.seed.hir_lowering` | `common` | `compiler` | `seed_coalesce_local_optional_type_context_2026-12-23` | Seed types an un-annotated '??'-bound immutable local as T? in surface-order-dependent context… |
| `E1-SEED` | `P1` | `open` | `compiler_seed` | `common` | `compiler` | `seed_chained_list_change_loses_the_second_2026-12-26` | Seed: a.push(2).push(3) keeps only the first push |
| `E1-SEED` | `P1` | `open` | `compiler_seed` | `common` | `compiler` | `seed_jit_bool_not_found_in_list_or_dict_remove_2026-12-26` | Seed JIT: contains on a list of bool is always false, and remove with a bool key does nothing |
| `E1-SEED` | `P1` | `open` | `compiler_seed` | `common` | `compiler` | `seed_unlisted_import_name_write_stays_local_2026-12-26` | Seed interpreter: a file can use a module variable that its import does not list, and a write… |
| `E1-SEED` | `P1` | `open` | `toolchain.bootstrap_seed` | `configuration_specific` | `compiler` | `compiled_for_loop_sees_write_through_second_holder_2026-12-26` | Seed: a for loop sees a write that goes through another holder of the same instance |
| `E1-SEED` | `P1` | `open` | `toolchain.bootstrap_seed` | `common` | `compiler` | `seed_interpreter_map_with_named_function_gives_nil_2026-12-25` | Seed interpreter: map and map_err of an Option or Result give nil when the argument is a named… |
| `E1-SEED` | `P1` | `open` | `toolchain.bootstrap_seed` | `common` | `compiler` | `seed_jit_second_concat_on_a_list_gives_no_list_2026-12-25` | Seed JIT: concat on a list that concat made answers nil |
| `E1-SEED` | `P1` | `open` | `toolchain.bootstrap_seed` | `common` | `compiler` | `seed_jit_with_as_value_in_text_crashes_2026-12-25` | Seed JIT: a program that prints the value of with ... as ends with SIGSEGV |
| `E1-SEED` | `P1` | `open` | `toolchain.bootstrap_seed` | `configuration_specific` | `compiler` | `seed_struct_deep_copied_for_imported_reader_2026-12-26` | Seed: a struct handed to an imported function is copied with everything below it, also when no… |
| `E2-BACKEND` | `P1` | `open` | `compiler.backend` | `common` | `compiler` | `array_fill_differs_by_lane_2026-12-25` | fill and sort_by on an array change it, do nothing, or are refused, depending on the lane |
| `E2-BACKEND` | `P1` | `open` | `compiler.backend` | `configuration_specific` | `compiler` | `native_returned_array_param_aliases_caller_2026-12-23` | Native: an array parameter returned by a function is the array of the caller |
| `E2-BACKEND` | `P1` | `open` | `compiler.backend` | `common` | `compiler` | `sort_of_plain_records_leaves_the_order_unchanged_2026-12-26` | sort() and sorted() on a list of plain records return it unsorted, without an error |
| `E2-BACKEND` | `P1` | `open` | `compiler.backend` | `common` | `compiler` | `sort_of_units_leaves_the_order_unchanged_2026-12-25` | sort() on a list of units returns the list unsorted, without an error |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `common` | `compiler` | `native_any_beside_number_and_nil_in_undeclared_join_2026-12-26` | Native: an any or T arm beside a number and nil in a join without a type prints an address or… |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `common` | `compiler` | `native_any_dict_merges_records_of_two_types_2026-12-25` | Native: two record types with the same number are one key in a Dict<any, V>, without an error |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `common` | `compiler` | `native_closure_captured_dict_get_option_not_opened_2026-12-25` | Native: a closure that captures the option of d.get(k) and is passed on or returned computes w… |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `configuration_specific` | `compiler` | `native_generic_optional_argument_untyped_2026-12-24` | Native: id(o) ?? d on an optional argument of a generic function gives a wrong value |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `common` | `compiler` | `native_generic_result_of_optional_element_coalesce_is_address_2026-12-24` | Native: f(xs) ?? d prints an address when a generic f returns T? with T optional |
| `E2-MIR` | `P1` | `in_progress` | `compiler.mir` | `configuration_specific` | `compiler` | `native_generic_tuple_other_results_2026-12-24` | Native: a tuple in a T? or [T] result, or from a method of a generic class, loses its member t… |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `common` | `compiler` | `native_item_of_mapped_list_beside_nil_reads_three_as_nil_2026-12-26` | Native: an item of the result of an untyped map beside a nil arm gives nil for the number 3 |
| `E2-MIR` | `P1` | `in_progress` | `compiler.mir` | `common` | `compiler` | `native_optional_list_copy_unequal_inside_containers_2026-12-23` | Native: a copied [T?] list inside a list, struct or enum value fails == |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `configuration_specific` | `compiler` | `native_record_element_binding_shares_2026-12-23` | Native: var b = xs[0] binds the record inside the array, so b.a = 9 changes xs |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `common` | `compiler` | `native_result_coalesce_is_a_wrong_value_2026-12-24` | Native code: result ?? d gives a raw number or an empty value |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `common` | `compiler` | `native_returned_struct_is_not_copied_2026-12-26` | Native code: a function that returns a struct held elsewhere hands out the original |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `common` | `compiler` | `native_undeclared_word_beside_nil_reads_three_as_nil_2026-12-26` | Native: an item of an undeclared list beside a nil arm gives nil for the number 3 |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `common` | `compiler` | `native_unit_write_in_place_reaches_other_copies_2026-12-25` | Native: writing into a unit value changes the value of the caller or an earlier copy, without… |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `common` | `compiler` | `native_untyped_param_cast_of_unit_gives_address_2026-12-25` | Native cast of a unit in a parameter without a type gives an address |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `common` | `compiler` | `text_index_char_compiler_codegen_switch_held_2026-11-03` | Held until phase 3 passes: pure-Simple compiler MIR/codegen switch so text[i] yields char (sta… |
| `E2-MIR` | `P1` | `open` | `compiler_mir` | `configuration_specific` | `compiler` | `native_array_of_trait_objects_stores_bare_records_2026-12-23` | Native: an array or dictionary of trait objects stores bare records and crashes on the first m… |
| `E2-MIR` | `P1` | `open` | `mir` | `configuration_specific` | `compiler` | `native_array_store_shares_source_2026-12-23` | Native: storing an existing array anywhere shares it with the source |
| `E2-MIR` | `P1` | `open` | `mir` | `configuration_specific` | `compiler` | `native_container_struct_tuple_equality_by_address_2026-12-23` | Native containers and generic == compare structs and tuples by address |
| `E2-RUNTIME` | `P1` | `in_progress` | `runtime.abi_sffi` | `common` | `sdk` | `native_integer_list_join_drops_elements_2026-12-23` | Native: join of a list of integers gives only the separators |
| `E3-UNCLS` | `P1` | `open` | `(unclassified)` | `unknown` | `compiler` | `caret_cs_jit_lane_never_frees_rss_growth_2026-11-14` | native AOT LLVM lane: the pure-Simple-compiled cs dashboard (cs_main.spl live loop) still leak… |
| `E3-UNCLS` | `P1` | `open` | `(unclassified)` | `unknown` | `compiler` | `declared_return_type_not_enforced_2026-08-09` | A function result of another type than declared is accepted: early return, question mark with… |
| `E3-UNCLS` | `P1` | `open` | `(unclassified)` | `unknown` | `compiler` | `duplicate_top_level_function_lane_divergence_2026-12-22` | Two top-level functions with the same name and signature in one file are accepted silently: th… |
| `E3-UNCLS` | `P1` | `open` | `(unclassified)` | `unknown` | `sdk` | `jit_ui_session_widget_props_read_back_empty_2026-12-23` | Under the JIT the ui.web session loses widget properties |
| `E3-UNCLS` | `P1` | `open` | `(unclassified)` | `unknown` | `sdk` | `native_build_target_flag_host_files_in_entry_closure_2026-12-24` | native-build --target selects the files of the host for the entry closure |
| `E3-UNCLS` | `P1` | `open` | `(unclassified)` | `unknown` | `compiler` | `native_cast_of_optional_read_other_kinds_wrong_2026-12-24` | Native: a cast of xs.last() is wrong for enum and text elements and for text and unit targets |
| `E3-UNCLS` | `P1` | `open` | `(unclassified)` | `unknown` | `compiler` | `native_declared_list_of_u64_prints_address_2026-12-24` | Native: a declared list with u64 numbers gives addresses |
| `E3-UNCLS` | `P1` | `open` | `(unclassified)` | `unknown` | `sdk` | `native_u8_array_oob_read_returns_zero_2026-12-23` | Native rc.78: an out-of-range [u8] read returns 0 and continues; a negative index counts from… |
| `E3-UNCLS` | `P1` | `open` | `(unclassified)` | `unknown` | `compiler` | `seed_cfg_condition_without_architecture_ignored_2026-12-24` | Rust seed ignores @cfg on a function unless it names an architecture |
| `E3-UNCLS` | `P1` | `open` | `(unclassified)` | `unknown` | `compiler` | `seed_continues_unrestricted_after_sandbox_setup_error_2026-12-24` | Rust seed runs the program after a sandbox setup error (fails open) |
| `E3-UNCLS` | `P1` | `open` | `(unclassified)` | `unknown` | `sdk` | `signing_status_pair_untyped_native_2026-12-24` | Signing through the runtime has an untyped result, and RSA is missing in the C runtime |
| `E3-UNCLS` | `P1` | `fixing` | `(unclassified)` | `unknown` | `compiler` | `smf_image_uses_host_not_build_target_2026-12-25` | compile to SMF uses host target instead of --target |
| `E3-UNCLS` | `P1` | `in_progress` | `(unclassified)` | `unknown` | `compiler` | `stage4_debug_cli_native_build_objectless_module_name_segv_2026-12-22` | Stage 4 debug CLI native-build crashes reading source.module_name |
| `E4-CORELIB` | `P1` | `open` | `core_lib.ftp` | `common` | `sdk` | `ftp_client_step_blocks_in_connect_and_lookup_2026-12-24` | A step of the FTP client waits in two places: one connect attempt (FtpDial.poll, client_channe… |
| `E4-CORELIB` | `P1` | `open` | `core_lib.io` | `common` | `compiler+sdk` | `duplicate_public_symbols_differing_return_types_jit_misdispatch_2026-08-09` | 373 co-compiled symbol collisions per spec run; identical-signature ones silently vacate |

## Appendix B — Active Essential Compiler & SDK TODOs (`92` items)

| Lane | Prio | Status | Component | Applicability | Effort (likely) | Domain | TODO ID | Description |
|---|---|---|---|---|---|---|---|---|
| `E1-HIR-FE` | `P1` | `open` | `compiler` | `common` | `90m` | `compiler` | `#339` | Staged migration: reject Option patterns on non-Option scrutinees (measure, ratchet new code,… |
| `E1-HIR-FE` | `P1` | `open` | `compiler` | `configuration_specific` | `90m` | `compiler` | `#751` | Qualify full native_crossmodule_result_u8 fixture and exact binary64 parser utility SSpec on a… |
| `E1-HIR-FE` | `P1` | `open` | `compiler` | `configuration_specific` | `90m` | `compiler` | `#762` | (remaining-integrated-perf-sspec) Execute exact merged performance regression inventory and ne… |
| `E1-HIR-FE` | `P1` | `open` | `compiler` | `configuration_specific` | `90m` | `compiler` | `#791` | (interp-jit-benchmark-qualification) Benchmark admitted interpreter, ExecIR, Fast/Optimized JI… |
| `E1-HIR-FE` | `P1` | `open` | `compiler` | `configuration_specific` | `90m` | `compiler` | `#1216` | Run library_unit_partition_sources_v1_spec.spl end to end on the deployed build after split ha… |
| `E1-HIR-FE` | `P1` | `open` | `compiler` | `configuration_specific` | `30m` | `compiler` | `#1321` | Verify raw and boxed environment lookups reject embedded NUL on Phase 4 and Windows. Qualify o… |
| `E1-HIR-FE` | `P1` | `open` | `compiler.semantic` | `common` | `210m` | `compiler` | `#955` | Repair strict warning and lint root causes |
| `E1-SEED` | `P1` | `open` | `toolchain.bootstrap_seed` | `multi_platform` | `480m` | `compiler` | `#725` | Rebuild and admit self-hosted release/1.0.0 compiler artifacts on native Windows and Linux inc… |
| `E1-SEED` | `P1` | `open` | `toolchain.bootstrap_seed` | `configuration_specific` | `30m` | `compiler` | `#752` | Complete the bootstrap phase command-owner fixture including Stage3 provenance and zero-output… |
| `E1-SEED` | `P1` | `open` | `toolchain.bootstrap_seed` | `configuration_specific` | `210m` | `compiler` | `#1468` | Make the seed's site-J entry copy of by-value value-struct parameters escape-aware (copy at th… |
| `E1-SEED` | `P1` | `open` | `toolchain.bootstrap_seed` | `configuration_specific` | `90m` | `compiler` | `#1534` | Fix bug seed_param_struct_escape_shares_array_buffer_2026-12-16: Seed JIT: escaping by-value s… |
| `E1-SEED` | `P1` | `open` | `toolchain.bootstrap_seed` | `configuration_specific` | `90m` | `compiler` | `#1536` | Fix bug stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16: Stage 2 parser copie… |
| `E2-BACKEND` | `P1` | `open` | `compiler.backend` | `configuration_specific` | `210m` | `compiler` | `#719` | Qualify authored DataFrame and Tile execution with release-matched LLVM |
| `E2-BACKEND` | `P1` | `open` | `compiler.backend` | `configuration_specific` | `unknown` | `compiler` | `#753` | Qualify preserved VHDL source-facade enum/codegen recovery using a source-matched self-hosted… |
| `E2-BACKEND` | `P1` | `open` | `compiler.backend` | `configuration_specific` | `30m` | `compiler` | `#795` | (remaining-algorithm-fixture-source) Qualify landed A10 structured JSON A12 allocation travers… |
| `E2-BACKEND` | `P1` | `open` | `compiler.backend` | `configuration_specific` | `90m` | `compiler` | `#1269` | Capture Stage 2 and Stage 3 LLVM empty aggregate runs with compiler and source digests. Restor… |
| `E2-BACKEND` | `P1` | `open` | `linker.elf` | `platform_specific` | `90m` | `compiler` | `#761` | (remaining-elf-optional-dso) Qualify pure Simple optional math DSO retention using real emitte… |
| `E2-BACKEND` | `P1` | `open` | `linker.object_parsing` | `platform_specific` | `30m` | `compiler` | `#1257` | Verify deployed keyed executable rollback, output visibility and backup disk cost during relin… |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `configuration_specific` | `90m` | `compiler` | `#758` | (hot-file-proxies) Investigate five largest source five import-heavy macro and aspect owners w… |
| `E2-MIR` | `P1` | `open` | `compiler.mir` | `configuration_specific` | `210m` | `compiler` | `#1530` | Fix bug caret_cs_jit_lane_never_frees_rss_growth_2026-11-14: native AOT LLVM lane: the pure-Si… |
| `E2-RUNTIME` | `P1` | `open` | `loader` | `configuration_specific` | `480m` | `compiler+sdk` | `#743` | (jit-loader-acceptance-leases) Qualify race-safe executable generation leases and concurrent p… |
| `E2-RUNTIME` | `P1` | `open` | `loader` | `configuration_specific` | `90m` | `compiler+sdk` | `#744` | (jit-loader-acceptance-cache) Qualify compiler-free persistent native cache hits with precise… |
| `E2-RUNTIME` | `P1` | `open` | `runtime` | `configuration_specific` | `210m` | `sdk` | `#581` | PARTIAL (#13403 rt_jit_sandbox_*): i64 / bool / text / any cross both ways and compiled code c… |
| `E2-RUNTIME` | `P1` | `open` | `runtime` | `configuration_specific` | `210m` | `sdk` | `#583` | PARTIAL (#13403): step budget exact (one tick per function entry and loop back-edge); deadline… |
| `E2-RUNTIME` | `P1` | `open` | `runtime` | `configuration_specific` | `210m` | `sdk` | `#588` | PARTIAL (#13403): division by zero, stack overflow in compiled code or in a runtime function,… |
| `E2-RUNTIME` | `P1` | `open` | `runtime.abi_sffi` | `configuration_specific` | `unknown` | `sdk` | `#754` | Qualify source-matched downstream flat-nil unwrap using the actual selected core-C archive and… |
| `E2-RUNTIME` | `P1` | `open` | `runtime.abi_sffi` | `configuration_specific` | `30m` | `sdk` | `#905` | SFFI crypto remaining: (a) DONE 2026-12-09 (PR #15738): C runtime externs in src/runtime/runti… |
| `E2-RUNTIME` | `P1` | `open` | `runtime.abi_sffi` | `platform_specific` | `30m` | `sdk` | `#913` | sffi_receipt_binding_linux_e2e: run the SFFI receipt-to-handle binding specs (unit/integration… |
| `E2-RUNTIME` | `P1` | `open` | `runtime.core` | `configuration_specific` | `30m` | `compiler+sdk` | `#1514` | Fix bug p4b_spec_run_sigsegv_invalid_array_handle_p4b_diagnostic_2026-12-16: P4b hand-linked b… |
| `E2-RUNTIME` | `P1` | `open` | `runtime.memory` | `multi_platform` | `90m` | `sdk` | `#728` | Qualify direct-startup measurement on native Windows and Linux with explicit short-process pea… |
| `E2-RUNTIME` | `P1` | `open` | `runtime.memory` | `common` | `210m` | `sdk` | `#1221` | Give the C runtime a struct-only marker (codegen-recorded struct-vs-class kind on struct alloc… |
| `E3-DRIVER` | `P1` | `open` | `compiler.driver` | `multi_platform` | `210m` | `compiler` | `#347` | Reduce source snapshot admission and materialization cost while preserving dependency invalida… |
| `E3-DRIVER` | `P1` | `open` | `compiler.driver` | `environment_specific` | `15m` | `compiler` | `#509` | Remove the @workaround backports from the P4 hand tree (simple-p4-spabtest-20261130: #13146, #… |
| `E3-DRIVER` | `P1` | `open` | `compiler.driver` | `multi_platform` | `210m` | `compiler` | `#727` | Build M00 M10 M20 and M30 independently in default and release-small profiles; validate exact… |
| `E3-DRIVER` | `P1` | `open` | `compiler.driver` | `platform_specific` | `90m` | `compiler` | `#731` | Repair and qualify native entry-object publication on Linux with LLVM and Cranelift including… |
| `E3-DRIVER` | `P1` | `open` | `compiler.driver` | `multi_platform` | `210m` | `compiler` | `#738` | Measure and optimize direct Hello World builds through normal admission and cache-hit dispatch… |
| `E3-DRIVER` | `P1` | `open` | `compiler.driver` | `configuration_specific` | `90m` | `compiler` | `#755` | (hot-file-profile) Rank top 20 comparable compile work units with actual file vs shard attribu… |
| `E3-DRIVER` | `P1` | `open` | `compiler.driver` | `configuration_specific` | `210m` | `compiler` | `#756` | (hot-file-wave-1) Optimize top ten measured compile work units with real SSpec and cold warm e… |
| `E3-DRIVER` | `P1` | `open` | `compiler.driver` | `environment_specific` | `30m` | `compiler` | `#885` | Owner claude. Remove the TODO 509 workarounds (@workaround backports in the P4 hand tree) once… |
| `E3-DRIVER` | `P1` | `open` | `compiler.driver` | `configuration_specific` | `480m` | `compiler` | `#1143` | P4 self-hosted compiler crashes with rejected invalid array handle before dereference -> SIGSE… |
| `E3-DRIVER` | `P1` | `open` | `compiler.driver` | `configuration_specific` | `90m` | `compiler` | `#1521` | Fix bug shard_worker_fallback_import_hir_relowered_2026-12-16: Per-file shard workers re-lower… |
| `E3-DRIVER` | `P1` | `open` | `compiler.driver` | `common` | `210m` | `compiler+sdk` | `#1532` | Fix bug native_build_tree_rss_no_default_budget_2026-12-16: native-build worker pools have no… |
| `E3-DRIVER` | `P1` | `open` | `toolchain.build_runner` | `configuration_specific` | `480m` | `compiler` | `#508` | Clean Phase 3a -> 3b -> 4 rebuild from a fixed frozen tree carrying #13146/#13194/#13235/#1326… |
| `E3-DRIVER` | `P1` | `open` | `toolchain.build_runner` | `environment_specific` | `480m` | `compiler` | `#882` | Owner claude. Build the non-hand-linked Phase 4 binary from P4 source /home/yoon/dev/simple-p4… |
| `E3-OPT-JIT` | `P1` | `open` | `compiler.optimization` | `common` | `480m` | `compiler` | `#341` | Finish item 7 typed planning, P6 metrics, generic coverage, guarded explain output, and admitt… |
| `E3-OPT-JIT` | `P1` | `open` | `compiler.optimization` | `multi_platform` | `480m` | `compiler` | `#729` | Run A01-A16 common algorithm suite using equivalent workload semantics and independent correct… |
| `E3-OPT-JIT` | `P1` | `open` | `compiler.optimization` | `configuration_specific` | `480m` | `compiler` | `#757` | (hot-file-wave-2) Re-rank and optimize next ten measured units without weakening language chec… |
| `E3-OPT-JIT` | `P1` | `open` | `compiler.optimization` | `configuration_specific` | `90m` | `compiler` | `#759` | (remaining-safe-array-codegen) Qualify safe checked array lowering and codegen with actual ali… |
| `E3-OPT-JIT` | `P1` | `open` | `jit` | `multi_platform` | `90m` | `compiler` | `#730` | Qualify source JIT and interpreter on admitted Windows and Linux CLI; enforce strict native ex… |
| `E3-OPT-JIT` | `P1` | `open` | `jit` | `configuration_specific` | `210m` | `compiler` | `#739` | (jit-loader-acceptance-runtime) Qualify a usable current self-hosted runtime and coherent boun… |
| `E3-OPT-JIT` | `P1` | `open` | `jit` | `configuration_specific` | `90m` | `compiler` | `#740` | (jit-loader-acceptance-gates) Execute the six acceptance specifications and validate CLI help… |
| `E3-OPT-JIT` | `P1` | `open` | `jit` | `configuration_specific` | `210m` | `compiler` | `#741` | (jit-loader-acceptance-rc73) Resolve exact RC73 producer provenance and verify the IfChain arr… |
| `E3-OPT-JIT` | `P1` | `open` | `jit` | `configuration_specific` | `480m` | `compiler` | `#745` | (jit-loader-acceptance-optimized) Qualify real Optimized tier execution and retained Bun HotSp… |
| `E3-OPT-JIT` | `P1` | `open` | `jit` | `configuration_specific` | `210m` | `compiler` | `#746` | (jit-loader-acceptance-platforms) Qualify exact 32-bit and 64-bit CPU OS ABI provider and prod… |
| `E3-OPT-JIT` | `P1` | `open` | `jit.cranelift` | `configuration_specific` | `480m` | `sdk` | `#716` | WASM engine step 4: compile wasm functions to native code (wasm -> Simple MIR -> Cranelift) wi… |
| `E3-OPT-JIT` | `P1` | `open` | `jit.cranelift` | `configuration_specific` | `480m` | `compiler` | `#742` | (jit-loader-acceptance-native) Qualify the first strict native JIT lane with typed ABI recursi… |
| `E4-CORELIB` | `P1` | `open` | `core_lib` | `multi_platform` | `210m` | `sdk` | `#365` | Qualify shared Simple Container providers on Windows Server Linux FreeBSD and macOS with SDN r… |
| `E4-CORELIB` | `P1` | `open` | `core_lib` | `common` | `unknown` | `sdk` | `#449` | Execute RFC6455 nonce16 and mask4 actual entropy failure propagation and full32bit mask vector… |
| `E4-CORELIB` | `P1` | `open` | `core_lib` | `common` | `210m` | `sdk` | `#782` | (release-extraction) Implement bounded safe extraction for the acquired archive envelope |
| `E4-CORELIB` | `P1` | `open` | `core_lib` | `common` | `30m` | `sdk` | `#784` | (resolver) Complete transitive registry constraint and graph-lock correctness |
| `E4-CORELIB` | `P1` | `open` | `core_lib` | `common` | `90m` | `sdk` | `#785` | (durable-store) Complete crash-consistent durable package store and concurrent writers |
| `E4-CORELIB` | `P1` | `open` | `core_lib` | `common` | `90m` | `sdk` | `#786` | (streaming) Complete exact binary streaming and archive compatibility |
| `E4-CORELIB` | `P1` | `open` | `core_lib` | `platform_specific` | `90m` | `sdk` | `#965` | Complete credential-storage hardening |
| `E4-CORELIB` | `P1` | `open` | `core_lib.crypto` | `common` | `unknown` | `sdk` | `#441` | Measure XXH3-128 production-owner branch outcomes to at least99percent with zero-hit inventory… |
| `E4-CORELIB` | `P1` | `open` | `core_lib.crypto` | `common` | `unknown` | `sdk` | `#442` | Execute pinned gxHash4.0.0 pureSimple vectors and binary caller specs; measure actual owner br… |
| `E4-CORELIB` | `P1` | `open` | `core_lib.crypto` | `common` | `unknown` | `sdk` | `#443` | Qualify common and OS BLAKE3-256 keyed derive and XOF boundary specs including rejection of ke… |
| `E4-CORELIB` | `P1` | `open` | `core_lib.crypto` | `common` | `unknown` | `sdk` | `#445` | Execute RSA-PSS dimension overflow and ECDSA signature framing positive and negative oracles t… |
| `E4-CORELIB` | `P1` | `open` | `core_lib.database` | `common` | `unknown` | `sdk` | `#447` | Execute SQLCipher4 independent KDF HMAC and authenticated reserve80 page fixtures plus plainSQ… |
| `E4-MCP-LSP` | `P1` | `open` | `developer_tools.mcp` | `configuration_specific` | `30m` | `compiler+sdk` | `#720` | Run the compiler library MCP and LSP smoke checks with an admitted self-hosted CLI |
| `E4-MCP-LSP` | `P1` | `open` | `developer_tools.mcp` | `configuration_specific` | `30m` | `sdk` | `#765` | (mi-context) Execute GDB MI affected core and MCP LSP context checks |
| `E4-MCP-LSP` | `P1` | `open` | `developer_tools.mcp` | `configuration_specific` | `30m` | `sdk` | `#766` | (mi-native) Qualify actual native GDB MI lifecycle |
| `E4-MCP-LSP` | `P1` | `open` | `developer_tools.mcp` | `common` | `30m` | `sdk` | `#790` | (mcp-lsp-native-endurance) Rebuild native simple_mcp_server and simple_lsp_mcp_server from rel… |
| `E4-MCP-LSP` | `P1` | `open` | `developer_tools.mcp` | `environment_specific` | `30m` | `sdk` | `#1503` | Register the Codex and Kimi MCP servers via config/mcp/install.shs (sh config/mcp/install.shs)… |
| `E4-TOOLCHAIN` | `P1` | `open` | `compiler.types` | `configuration_specific` | `30m` | `compiler` | `#1522` | Fix bug stage2_unit_mode_float_text_doc_generator_2026-12-17: Stage 2 test_runner_build fails… |
| `E4-TOOLCHAIN` | `P1` | `open` | `infrastructure.ci` | `environment_specific` | `90m` | `sdk` | `#781` | (release-acquisition) Implement authenticated artifact acquisition bound to approved provider… |
| `E4-TOOLCHAIN` | `P1` | `open` | `testing.sspec` | `configuration_specific` | `30m` | `sdk` | `#65` | T1 gate open: all Modern SSpec evidence verified on the Rust bootstrap seed. When a self-hoste… |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain` | `platform_specific` | `210m` | `sdk` | `#770` | (linux-compiler) Produce qualified Linux LLVM FullCLI for package filesystem tests |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain` | `platform_specific` | `30m` | `sdk` | `#771` | (linux-update) Execute Git update recovery filesystem SSpec on Linux |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain` | `platform_specific` | `90m` | `sdk` | `#772` | (linux-publication) Execute local registry publication filesystem SSpec on Linux |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain` | `configuration_specific` | `30m` | `sdk` | `#774` | (manual-offline) Execute signed offline package manager manual scenario |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain` | `environment_specific` | `90m` | `sdk` | `#775` | (hosted-origin) Configure approved trusted HTTPS registry origin |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain` | `environment_specific` | `unknown` | `sdk` | `#776` | (hosted-writer) Connect verified immutable snapshot dependencies to publisher activation |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain` | `environment_specific` | `90m` | `sdk` | `#778` | (hosted-admission) Qualify publisher registration release admission and moderation |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain` | `environment_specific` | `210m` | `sdk` | `#779` | (hosted-live) Qualify actual live publication and installation on approved HTTPS origin |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain` | `configuration_specific` | `210m` | `sdk` | `#787` | (platforms) Qualify supported host target ABI and payload relocation contracts |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain` | `configuration_specific` | `210m` | `compiler+sdk` | `#880` | Resume Stage 3 from the admitted Stage 2 of pin e816c36e78f and close perf report section 6 it… |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain.cli` | `environment_specific` | `90m` | `sdk` | `#319` | After Linux bootstrap succeeds, run canonical FreeBSD QEMU --full and verify the admitted Phas… |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain.cli` | `configuration_specific` | `90m` | `sdk` | `#1484` | Fix bug native_build_one_worker_pool_oom_14_modules_6gb_2026-12-16: native-build one-worker po… |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain.debugger` | `configuration_specific` | `unknown` | `sdk` | `#764` | (mi-spec) Execute strict GDB MI command receipt acceptance scenarios |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain.packaging` | `configuration_specific` | `210m` | `sdk` | `#763` | (mi-fullcli) Obtain source-matched admitted FullCLI for GDB MI acceptance |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain.packaging` | `configuration_specific` | `30m` | `sdk` | `#773` | (manual-standard) Execute seven package manager manual scenarios |
| `E4-TOOLCHAIN` | `P1` | `open` | `toolchain.packaging` | `configuration_specific` | `90m` | `sdk` | `#777` | (hosted-pointer) Verify exact hosted snapshot pointer after activation |

## Appendix C — `verification_pending` `P0`/`P1` Compiler & SDK Summary

### `P0` `verification_pending` Items (`3`)

| Kind | ID | Component | Title / Description |
|---|---|---|---|
| `bug` | `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` | `compiler.mir` | Isolated-thread raw worker argument heuristic is test-order dependent (flaky) |
| `bug` | `native_parameter_struct_fields_all_read_at_offset_zero_2026-12-24` | `compiler.mir` | Native code reads every field of a struct parameter from offset 0; std SDN parse refuses all lists… |
| `todo` | `#320` | `compiler.driver` | Qualify macOS jobs=8 below 1000000000 bytes: SCV scratch/cold-batch fixes reduced the focused compi… |

### `P1` `verification_pending` Counts by Component

| Component | P1 VP Bugs | P1 VP TODOs |
|---|---:|---:|
| `compiler.mir` | `24` | `1` |
| `(unclassified)` | `16` | `0` |
| `compiler.driver` | `11` | `2` |
| `compiler.backend` | `5` | `2` |
| `compiler.hir` | `5` | `0` |
| `toolchain.bootstrap_seed` | `4` | `0` |
| `core_lib.io` | `3` | `0` |
| `linker` | `1` | `2` |
| `compiler.frontend` | `2` | `0` |
| `toolchain` | `0` | `2` |
| `mir` | `2` | `0` |
| `lib.aop` | `1` | `0` |
| `infrastructure.ci` | `0` | `1` |
| `runtime` | `1` | `0` |
| `testing.spec_runtime` | `0` | `1` |
| `lib.nogc_async_mut.net_service` | `1` | `0` |
| `compiler.types` | `1` | `0` |
| `apps.gui` | `1` | `0` |
| `apps.browser` | `1` | `0` |
| `core_lib.crypto` | `0` | `1` |
| `compiler.frontend.lexer` | `1` | `0` |
| `toolchain.cli` | `1` | `0` |
| `core_lib.sffi` | `1` | `0` |
