# Wave N1 Evidence — `interpreter_bare_module_const_assign_resolves_foreign_const_2026-11-30`

- **Date:** 2026-12-21
- **Lane:** `wave-n1-rust-bare-module-const` (`wave-h-rust-fixer`)
- **Base SHA:** `04dc9bed529771fc80356190a9f4af5b0a2c8e00`
- **Branch:** `work/rel100-carbon-wave-n1-rust-bare-module-const-20261221`
- **Host:** `linux_aarch64`
- **Base seed SHA-256:** `5b3c5511236a3f60a3caec7f59bf201ce0104e9a53eca1de0ca89ad5de1f602a`
- **Rebuilt seed SHA-256:** `a8f042a865d3ff529da55ac11b299f76e706df66f61d987166fbea1752ef39e1`

## Summary of Changes (including Round-1 & Round-2 Neon XHigh Review Fixes)

1. **`src/compiler_rust/compiler/src/pipeline/module_loader.rs`**
   - Kept `declare_bare_top_level_assignments(items: &mut [Node])` intact for existing callers/tests, delegating to `declare_bare_top_level_assignments_with_options(items, extra_bound, entry_immutable_pattern)`.
   - Guarded `pub(crate) fn is_all_caps_ident` with `!name.ends_with('_')` (P1-2) so `FOO_ = 1; FOO_ = 2` remains mutable on both entry and imported modules.
   - Enabled bare top-level assignment rewriting on the entry module (`entry_immutable_pattern = importing_capabilities.is_none()`):
     - `ALL_CAPS` non-trailing-`_` unbound bare assignments (`FOO_K = 1`) rewrite to `Node::Let(Mutability::Immutable)`.
     - Trailing-`_` unbound bare assignments (`x_ = 1`, `FOO_ = 1`) rewrite to `Node::Let(Mutability::Mutable)` on both entry and imported modules (clearing any stale foreign `CONST_NAMES` entry and creating an owned global).
     - Lowercase non-`_` entry bare assignments (`x = 1`) remain `Node::Assignment` for `interpreter_eval.rs` isolation and `node_exec.rs` `IMMUTABLE_VARS` tracking.
     - Explicit imports (`use pkg.a.{FOO_K}`) and `var`/`val`/`const`/`static` declarations remain in `bound_names`, keeping `FOO_K = 1` as `Node::Assignment` -> `cannot assign to const 'FOO_K'`.
   - Added cycle-safe, cached glob-import export collector (`collect_glob_import_bindings` + `collect_exported_global_names_from_path`) gated by `has_candidate_bare_top_level_assignment`:
     - Scans `ImportTarget::Glob` on `UseStmt`, non-empty-path `ExportUseStmt`, `CommonUseStmt`, and `MultiUse`.
     - Collects top-level `Let`/`Const`/`Static`, bare `Node::Assignment` (P2-1), and re-exports (including transitive glob re-exports with `visited` cycle guard) using `peek_module_source_text` and `shared_source_reuse`.
     - Ordered `.shs` auto-import (`std.shell.*`) ahead of bare-assignment/glob analysis (P2-3).
   - Added 7 Rust unit tests covering entry `ALL_CAPS` vs lowercase, entry explicit import, glob `extra_bound`, trailing-`_` (`FOO_`, `x_`) mutability on entry and imported modules, entry `var x` and `var FOO_K` reassignments (P2-2), transitive/cyclic glob re-exports, and bare top-level assignment in glob-imported modules.
2. **`src/compiler_rust/compiler/src/interpreter_eval.rs`**
   - Added entry-file isolation arm on `Node::Assignment` (Round-1 P1-1 + Round-2 P1-1) when `statement_owner.is_none()`, `AssignOp::Assign`, `!name.ends_with('_')`, `!module_loader::is_all_caps_ident(name)`, `!entry_imported_names.contains(name)`, `!entry_glob_exports_name(name)`, `owned_global("<entry>", name).is_none()`, and not in `owner_bindings("<entry>")`:
     - Tracks `entry_imported_names: HashSet<String>` across all `Node::UseStmt` variants (`Glob`, `Group` single/aliased, `Single`, `Aliased`).
     - Added cycle-safe `entry_glob_exports_name(name)` walking `owner_glob_sources("<entry>")` transitively so flattened glob imports (`CommonUseStmt`/`ExportUseStmt`/`MultiUse`) without a retained `Node::UseStmt` are also guarded.
     - Temporarily removes `name` from `CONST_NAMES`, `IMMUTABLE_VARS`, `MODULE_GLOBALS`, and `env` during `exec_node` (restoring all four on `Err`), preventing foreign `CONST_NAMES` poisoning and preventing `node_exec.rs` from routing the write through `sync_flat_global` into a foreign owner store.
     - Records `<entry>` ownership via `record_flattened_global(None, name, value)` and marks `global_views.entry_rebound` so foreign `a_get()` stays intact and subsequent `x = 2` hits `IMMUTABLE_VARS` (`cannot reassign to immutable variable 'x'`).
3. **`test/01_unit/compiler/interpreter/bare_module_const_assign_entry_and_diag_spec.spl`**
   - Portable, leak-free spec using `std.spec.engine_probe.{run_under_engine}`, `get_temp_dir()` with trailing `/` and `\` trimmed, `dir_remove` cleanup, built-in matchers only, zero `W-STR-BRACE-001`/`002` warnings, zero machine-local paths.
   - Covers 13 cases: entry-file twin (`interpret` + `jit` both produce `a=10 e=1`), entry explicit import rejection, entry glob import rejection, imported-module glob import rejection, defining-file diagnostic attribution for both `const` (`bad_const.spl:2:7`) and `val` (`bad_val.spl:2:9`) reassignments, entry lowercase bare immutability rejection, entry lowercase vs foreign `val` and foreign `var`, entry trailing-`_` vs foreign `val`, entry `FOO_ = 1; FOO_ = 2`, glob import of bare-assigned `FOO_K = 10`, glob import of lowercase `val x = 10` (`cannot assign to const 'x'`), and glob import of lowercase `var x = 10` (`x = 1; x = 2` stays mutable, `a=10 e=2`).

## Subtle Findings

- **JIT entry-path demotion note:** Under `SIMPLE_EXECUTION_MODE=jit SIMPLE_RUNTIME_MODE=jit`, `src/compiler_rust/driver/src/exec_core.rs:1827` checks `jit_entry_skipped_statements` on the raw unflattened AST before `module_loader.rs` rewrites entry `FOO_K = 1` to `Node::Let`. Therefore the seed emits `[engine-demotion] reason=jit-compile-error detail=module has 1 top-level statement(s) that the JIT entry path would silently skip (it calls main only); falling back to interpreter` and exits `0` printing `a=10 e=1` rather than skipping or failing.
- **Glob binding marker timing:** During `entry_glob` tracing (`SIMPLE_DEBUG_DUPDISPATCH=1`), `[bind-glob]` only recorded `local=*` for `use pkg.a.*`; adding `!crate::pipeline::module_loader::is_all_caps_ident(name)` to the `interpreter_eval.rs` isolation arm ensured glob-guarded `FOO_K = 1` stays in the normal `CONST_NAMES` check path and rejects `cannot assign to const 'FOO_K'`.
- **Glob-imported `var` write-through (pre-existing):** `patterns.rs:1306-1309` (`sync_flat_global`) updates `MODULE_GLOBALS` and `set_owned_global(CURRENT_EXEC_MODULE.unwrap_or("<entry>"), name, value, false)` with `create = false`. Thus `use pkg.a_lower_var.*; x = 1; x = 2` updates `<entry>`'s `env["x"]` / `MODULE_GLOBALS["x"]` to `2` while leaving `pkg/a_lower_var.spl`'s owner store at `10` (`a=10 e=2`, `rc=0`, matching explicit `use pkg.a_lower_var.{x, a_get}; x = 1` which also kept `a=10`). The `x = 1; x = 2` pass proves `x` bypassed entry lowercase immutability isolation and stayed mutable.
- **Defining-file diagnostic attribution:** Already fixed at base via `error.rs:680` (`private_call_caller()`) + `interpreter_eval.rs:1163` (`ExecModuleGuard::enter(statement_owner.as_ref())`); now pinned for both `const` (`bad_const.spl:2:7`) and `val` (`bad_val.spl:2:9`).

## Verification Results

### Rust Unit Tests & Bootstrap Build
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib pipeline::module_loader -- --test-threads=1` -> `ok. 69 passed; 0 failed; 1 ignored`
- `cargo build --manifest-path src/compiler_rust/Cargo.toml --profile bootstrap -p simple-driver --bin simple` -> `Finished bootstrap profile [optimized]` (SHA-256 `a8f042a865d3ff529da55ac11b299f76e706df66f61d987166fbea1752ef39e1`)

### Core Interpreter Specs (rebuilt seed)
- `test/01_unit/compiler/interpreter/bare_module_const_assign_owner_spec.spl` (`--mode=interpreter`): `3 total, 3 passed, 0 failed` (`rc=0`)
- `test/01_unit/compiler/interpreter/bare_module_const_assign_transitive_spec.spl` (`--mode=interpreter`): `3 total, 3 passed, 0 failed` (`rc=0`)
- `test/01_unit/compiler/interpreter/bare_module_const_assign_entry_and_diag_spec.spl` (`--mode=interpreter`, default `TMPDIR`): `13 total, 13 passed, 0 failed` (`rc=0`)
- `test/01_unit/compiler/interpreter/bare_module_const_assign_entry_and_diag_spec.spl` (`--mode=interpreter`, `TMPDIR=/tmp/`): `13 total, 13 passed, 0 failed` (`rc=0`, `tmp.* before=124 after=124 leaked_bmc=0`)
- Brace warnings on new spec: `0`

### Adjacent Specs (rebuilt seed)
- `cross_module_name_collision_resolution_spec.spl`: `3/3 PASS` (`rc=0`)
- `cross_module_owned_fn_resolution_spec.spl`: `17/17 PASS` (`rc=0`)
- `local_shadows_module_global_spec.spl`: `2/2 PASS` (`rc=0`)
- `local_shadows_module_global_write_through_spec.spl`: `1/1 PASS` (`rc=0`)
- `module_global_me_method_assign_spec.spl`: `2/2 PASS` (`rc=0`)
- `imported_toplevel_if_assign_prevention_spec.spl`: `2/2 PASS` (`rc=0`)
- `imported_toplevel_if_assign_repro_spec.spl`: `1/1 PASS` (`rc=0`)
- `private_fn_aliased_import_visibility_spec.spl`: `5/5 PASS` (`rc=0`)
