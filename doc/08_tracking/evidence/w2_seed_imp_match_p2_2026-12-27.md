# W2 Rust-Seed Import & Match P2 Evidence Receipt (2026-12-27)

**Lane:** `W2-SEED-IMPORT-MATCH-P2`
**Host:** Linux x86_64
**Base branch / SHA:** `origin/release/1.0.0` at `fa69f8b79b`
**Work branch:** `work/rel100-w2-seed-imp-match-p2-20261227`
**Tracker discipline:** Single-writer rule preserved (`doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/bug/db/*.sdn` untouched).

---

## Summary & Recommended Dispositions

| Bug ID | Root Cause | Fix | Recommended Disposition |
|--------|------------|-----|-------------------------|
| `seed_match_arm_named_constant_takes_every_value_2026-12-25` | In both HIR (`lower_pattern_condition_stmt` / `collect_pattern_bindings`) and the interpreter (`interpreter_patterns.rs`), bare `Pattern::Identifier` arms over non-enum subjects fell through to an irrefutable binding (`Bool(true)` / `bindings.insert`), so `case NET_SEND:` or `A:` swallowed every value without comparing against the module constant or diagnosing unknown capitalized names. | Resolved capitalized/SCREAMING_SNAKE bare `Pattern::Identifier` arms against known immutable module-level constants (including imported and owner-qualified globals) in both HIR (`resolve_match_const_pattern`, `match_const_eq_expr`, `collect_pattern_bindings`, `subpattern_condition_typed`, plus `immutable_globals` recording in `import_loader.rs`) and interpreter (`IMMUTABLE_MODULE_GLOBALS` + `match_arm_matches_in_env` / `resolve_match_constant`), emitting equality checks without binding; refused unknown/mutable capitalized bare arms in both engines while keeping lowercase bare names as normal bindings. | **CLOSE** |
| `seed_two_explicit_imports_of_one_name_last_wins_silently_2026-12-24` | `reject_return_only_imports` in `pipeline/module_loader.rs` collected conflicting explicit import pairs per `(scope, local)` but only errored on annotated non-generic functions differing solely in return type, silently letting the last explicit import win for `use one.{f}` + `use two.{f}` (any file) and `export use one.{f}` + `export use two.{f}` (imported modules). | Generalized `reject_return_only_imports` to collect all `Node::Function` definitions, follow re-export edges (`Visibility::Public` explicit/glob markers and package `__init__.spl` bare exports) to canonical defining `(owner, name)` targets, and reject any pair of explicit imports (or imported-module re-exports) that resolve to distinct function definitions, while preserving return-only wording, diamond re-exports of one definition, distinct aliases, glob+explicit precedence, entry-file two-reexport call-time refusal, and plain `use` over entry-file `export use`. | **CLOSE** |
| `seed_native_mut_reference_to_aliased_struct_stops_2026-12-25` | `native_project/imports.rs` stored only a flat project-wide bare-name `value_kinds` table populated from `Struct`/`Class` items; type aliases (`type P = Slot`) were absent and bare names that were a `struct` in one module and a `class` in another were erased to `None`. Native callers that did not import the target struct saw `borrow_writes_in_place == false` and emitted `rt_mut_param_take(0)` while the callee wrote in place without `rt_mut_param_set`, crashing at runtime. Additionally, `import_loader.rs` and `calls.rs` consulted unresolved AST `fn_param_borrowed` before `project_borrowed_params`. | Recorded `ItemSummary::TypeAlias`, per-module `owned_value_kinds`, and per-module `type_aliases` in `native_project/imports.rs`; resolved every `&mut` parameter's `BorrowedParam::Named` in the callee's own module (`resolve_borrowed_param_in_module`, following local types, chained aliases, array aliases, imported/`as`-aliased types, and facade re-exports) to `BorrowedParam::InPlace` or `BorrowedParam::WriteBack` (for both free functions and methods); prioritized `project_borrowed_params` in `import_loader.rs`, `module_pass.rs`, and `calls.rs`, and hashed `borrowed_params.methods` into the native project fingerprint. | **CLOSE** |

---

## Bug 1: `seed_match_arm_named_constant_takes_every_value_2026-12-25`

### Findings & Fix
- **Files modified:**
  - `src/compiler_rust/compiler/src/hir/lower/expr/control.rs`: added `resolve_match_const_pattern` and `match_const_eq_expr` (using `rt_string_eq` for text/char constants and `BinOp::Eq` otherwise, respecting flattened global ownership/import visibility), updated `collect_pattern_bindings` to exclude resolved constants from arm bindings, and updated `subpattern_condition_typed` for nested constant patterns (`case (A, B):`).
  - `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs`: updated `lower_pattern_condition_stmt` (`Pattern::Identifier`) to compare against known immutable module constants when not shadowed by a local, and to refuse unknown/mutable capitalized bare arm names (matching enum-variant refusal) while keeping lowercase names as bindings.
  - `src/compiler_rust/compiler/src/hir/lower/import_loader.rs`: recorded imported `Node::Const`, immutable `Node::Static`, immutable `Node::Let`, and aliased immutable globals in `self.immutable_globals`.
  - `src/compiler_rust/compiler/src/interpreter_state.rs`, `src/compiler_rust/compiler/src/interpreter/mod.rs`, `src/compiler_rust/compiler/src/interpreter_eval.rs`: tracked immutable module-level globals per `(owner, name)` in `IMMUTABLE_MODULE_GLOBALS` (cleared on reset and preserved across thread-state snapshots).
  - `src/compiler_rust/compiler/src/interpreter_patterns.rs`, `src/compiler_rust/compiler/src/interpreter/expr/control.rs`, `src/compiler_rust/compiler/src/interpreter_control.rs`, `src/compiler_rust/compiler/src/interpreter_call/block_execution.rs`: added `match_arm_matches_in_env` + `resolve_match_constant` so the interpreter compares capitalized bare match arms against visible immutable module constants via `nullable_eq` (without binding) and refuses unknown/mutable capitalized top-level arms symmetrically with HIR.
  - `src/compiler_rust/compiler/tests/match_const_pattern.rs`: added 4 dual-engine (interpreter + JIT) integration tests covering `val A: u32 = 2; val B: u32 = 3`, `case A:` / `A:` syntax, struct-field subjects, imported/text/or/tuple constants, refusal of unknown/mutable capitalized names, and preservation of lowercase binders.

### Verification Evidence
- **Rust unit & integration tests:**
  - `cargo test -p simple-compiler --test match_const_pattern -- --test-threads=1`: `4 passed; 0 failed`
  - `cargo test -p simple-compiler --lib -- --test-threads=1 interpreter_patterns::tests pattern_case_naming::tests`: passed within `154 passed; 0 failed` lib run
- **SSpec passing paths (`--mode=interpreter --no-db`, with rebuilt seed binary in `SIMPLE_SEED_BIN` & `SIMPLE_BINARY`):**
  - `test/01_unit/compiler/seed/seed_match_arm_named_constant_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/compiler/seed/seed_match_arm_named_constant_prevention_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/03_system/feature/usage/pattern_matching_spec.spl` (existing): `executed=11 passed=11 failed=0`
  - `test/03_system/feature/usage/parser_match_expression_spec.spl` (existing): `executed=9 passed=9 failed=0`
  - `test/01_unit/bugs/interp_return_in_match_expression_spec.spl` (existing): `executed=6 passed=6 failed=0`

---

## Bug 2: `seed_two_explicit_imports_of_one_name_last_wins_silently_2026-12-24`

### Findings & Fix
- **Files modified:**
  - `src/compiler_rust/compiler/src/pipeline/module_loader.rs`: generalized `reject_return_only_imports` to collect all `Node::Function` definitions, track `(scope, is_reexport, local)` explicit marker groups, transitively resolve re-export edges (`Visibility::Public` explicit/glob markers and package `__init__.spl` bare exports) via `resolve_function_defs`, and return a semantic error whenever two explicit imports (or two imported-module re-exports) resolve to distinct function definitions — preserving the `"differ only in return type"` diagnostic when applicable, allowing diamond re-exports to one canonical definition, allowing distinct aliases, and keeping plain `use` over entry-file `export use` intact.
  - `src/compiler_rust/compiler/tests/entry_reexport_binding.rs`: added `two_explicit_imports_of_different_functions_are_refused` (entry `use` in both orders, aliased collision, facade conflict, imported-module `use` conflict, imported-module `export use` conflict via named and glob import) and `diamond_reexport_and_distinct_aliases_stay_valid` (both interpreter and JIT).
  - `src/compiler_rust/compiler/tests/return_only_imports.rs`: updated `aliases_and_distinct_input_types_remain_valid` for Decision 31 on the flattened loader while preserving distinct-alias acceptance and keeping all runtime unflattened tests passing.

### Verification Evidence
- **Rust unit & integration tests:**
  - `cargo test -p simple-compiler --test entry_reexport_binding -- --test-threads=1`: `6 passed; 0 failed`
  - `cargo test -p simple-compiler --test return_only_imports -- --test-threads=1`: `7 passed; 0 failed`
  - `cargo test -p simple-compiler --lib -- --test-threads=1 module_loader::tests`: passed within `154 passed; 0 failed` lib run
- **SSpec passing paths (`--mode=interpreter --no-db`, with rebuilt seed binary in `SIMPLE_SEED_BIN` & `SIMPLE_BINARY`):**
  - `test/01_unit/compiler/seed/seed_two_explicit_imports_conflict_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/compiler/seed/seed_two_explicit_imports_conflict_prevention_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/bugs/entry_file_reexport_binding_repro_spec.spl` (existing): `executed=2 passed=2 failed=0`
  - `test/01_unit/bugs/entry_file_reexport_binding_prevention_spec.spl` (existing): `executed=3 passed=3 failed=0`

---

## Bug 3: `seed_native_mut_reference_to_aliased_struct_stops_2026-12-25`

### Findings & Fix
- **Files modified:**
  - `src/compiler_rust/compiler/src/hir/lower/lowerer.rs`: added `BorrowedParam::InPlace` and `BorrowedParam::WriteBack` variants and `BorrowedParams::methods`.
  - `src/compiler_rust/compiler/src/pipeline/native_project/imports.rs`: recorded `ItemSummary::TypeAlias`, per-module `owned_value_kinds` (structs/classes/enums/traits), `type_aliases`, and `pending_borrowed_functions`/`pending_borrowed_methods`; added `resolve_borrowed_param_in_module` to decide each `&mut` parameter's kind in the callee's own module (following local structs/classes, chained type aliases, array aliases, imported/`as`-aliased types, and facade re-exports).
  - `src/compiler_rust/compiler/src/hir/lower/import_loader.rs`, `src/compiler_rust/compiler/src/hir/lower/module_lowering/module_pass.rs`, `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`: preferred callee-resolved `project_borrowed_params` rows over raw AST `borrowed_param_row` for imported functions/aliases/methods and resolved local type aliases in `borrow_writes_in_place`.
  - `src/compiler_rust/compiler/src/pipeline/native_project/mod.rs`: hashed `borrowed_params.methods` into the native project fingerprint.
  - `src/compiler_rust/compiler/src/pipeline/native_project/tests.rs`: added `build_import_map_resolves_borrowed_param_kind_in_callee_module` covering direct alias, chained alias, array alias, colliding `struct Item` vs `class Item`, class alias, `as`-aliased import, and facade re-export alias.

### Verification Evidence
- **Rust unit tests:**
  - `cargo test -p simple-compiler --lib -- --test-threads=1 build_import_map_resolves_borrowed_param_kind_in_callee_module`: `1 passed; 0 failed`
- **SSpec passing paths (`--mode=interpreter --no-db`, with rebuilt seed binary in `SIMPLE_SEED_BIN` & `SIMPLE_BINARY`, executing real `native-build --entry-closure` binaries):**
  - `test/01_unit/compiler/seed/seed_native_mut_ref_aliased_struct_repro_spec.spl`: `executed=2 passed=2 failed=0` (native binary output `2,11`)
  - `test/01_unit/compiler/seed/seed_native_mut_ref_aliased_struct_prevention_spec.spl`: `executed=2 passed=2 failed=0` (native binary output `12,60`)
  - `test/01_unit/bugs/seed_mut_reference_struct_fields_spec.spl` (existing): `executed=15 passed=15 failed=0`
  - `test/01_unit/bugs/seed_jit_mut_colon_param_repro_spec.spl` (existing): `executed=1 passed=1 failed=0`
  - `test/01_unit/bugs/seed_jit_mut_colon_param_prevention_spec.spl` (existing): `executed=1 passed=1 failed=0`
