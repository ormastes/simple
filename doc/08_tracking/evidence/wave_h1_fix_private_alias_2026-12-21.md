# Wave H1 Evidence — Seed Interpreter Aliased Dotted Import Private Visibility Fix (`2026-12-21`)

- **Bug:** `interp_private_names_leak_across_modules_2026-11-05` (`P2`)
- **Lane:** Wave H Lane H1 (`wave-h1-fix-private-alias`)
- **Base (`H_BASE`):** `0c85b401ff89d60236981a5f0caab5b2d4fdec65`
- **Branch:** `work/rel100-carbon-wave-h1-fix-private-alias-20261221`
- **Environment:** `linux_aarch64`
- **Rebuilt Seed SHA-256:** `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e` (`cargo build --profile bootstrap --bin simple`, bounded `MemoryMax=8G`, `CARGO_BUILD_JOBS=2`)

## Root Cause

In `src/compiler_rust/compiler/src/interpreter_module/module_loader.rs`:

1. `check_private_use_names` delegated exclusively to `requested_group_import_names`, which only returned `Some(...)` for braced `ImportTarget::Group(...)` imports.
2. In `load_and_merge_module`, dotted single and aliased symbol imports (`use app.sub.lib_mod.secret_helper` and `use app.sub.lib_mod.secret_helper as sh`) fail initial module path resolution, enter the parent-module fallback, rewrite the recursive load to `ImportTarget::Single("lib_mod")`, and then extract `item_name` directly from `exports_dict` without running `check_private_use_names`.
3. Because the alias bound the extracted `Value::Function` directly in the caller's environment, calling `sh()` bypassed `check_private_call_visibility` and printed `42` with `RC=0` on the seed interpreter.

## Minimal Fix

`src/compiler_rust/compiler/src/interpreter_module/module_loader.rs`:

- Added `module_logical_stem(module_path)` (handles `*.spl`, `*/mod.spl`, `*/__init__.spl`, and numbered directory prefixes such as `10.frontend/__init__.spl`) and `requested_private_check_names(use_stmt, module_path)`.
- Kept `requested_group_import_names` and all 4 of its other callers completely unchanged.
- Extracted `check_private_use_name_list(requested, current_file, module_path, module_label, provided)` so both `check_private_use_names` and the parent-module fallback in `load_and_merge_module` share the exact same visibility logic (including `test/**` exemption, same-directory sibling exception excluding `_`-prefixed names, `pub(friend)` / `internal_export`, `export` re-exports, and `scripts/check/private_import_baseline.txt`).
- In `load_and_merge_module`'s parent-module fallback, enforced `check_private_use_name_list(std::slice::from_ref(&item_name), current_file, &parent_module_path, &parent_parts.join("."), &provided)?` before extracting `item_name` from `exports_dict` (catches even the same-name case `use app.sub.lib_mod.lib_mod as lm`).
- Guarded the two normal-path `check_private_use_names` call sites (where `resolve_module_path_for_importer(&parts)` already resolved `parts` as a module file) with `if matches!(use_stmt.target, ImportTarget::Group(_))` so module aliases can never false-positive even under symlink/alias path remappings.
- Added 5 Rust unit tests in `private_fn_visibility_tests`:
  - `aliased_dotted_import_of_private_fn_is_an_error`
  - `single_dotted_import_of_private_fn_is_an_error`
  - `aliased_dotted_import_of_pub_fn_is_allowed`
  - `aliased_module_import_is_allowed`
  - `load_and_merge_fallback_blocks_dotted_private_symbols_and_allows_pub_and_module_alias`

## Architectural Honesty Note

`src/compiler_rust/compiler/src/interpreter_module/module_evaluator/evaluation_helpers.rs:329` still inserts non-`main` `Node::Function` definitions into `global_functions` without filtering on visibility. The cross-module leak is now guarded at all import and call visibility boundaries (braced import, glob import, no-import call, dotted single import, and dotted aliased import) on both `interpret` and `jit` lanes.

## Verification Receipts

1. **Cargo unit tests (`rust_cargo_test`, empty `artifact_digest`):**
   - Command: `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib private_fn_visibility_tests` (bounded `MemoryMax=8G`, `CARGO_BUILD_JOBS=2`)
   - Result: `10 passed; 0 failed; 0 ignored; 0 measured; 6315 filtered out; finished in 0.01s`
   - Receipt: `rcpt_h1_cargo_priv_vis_20261221`
2. **Existing prevention spec (`interpreter`):**
   - Spec: `test/01_unit/compiler/95.interp/interpreter/private_fn_call_visibility_spec.spl --mode=interpreter`
   - Result: `outcome=OK declared>=3 executed=3 passed=3 failed=0` (`RC=0`)
   - Receipt: `rcpt_h1_priv_call_spec_20261221`
3. **New reproducer spec (`interpreter` + `jit` via `std.spec.engine_probe.{run_under_engine}`):**
   - Spec: `test/01_unit/compiler/interpreter/private_fn_aliased_import_visibility_spec.spl --mode=interpreter`
   - Covers: aliased dotted private fn rejected (`interpret` & `jit`), single dotted private fn rejected (`interpret` & `jit`), aliased dotted `pub fn` allowed (`interpret` & `jit`), and module alias allowed even with same-named private fn (`interpret` & `jit`). Temp dirs under `get_temp_dir()` are cleaned up before every `expect(...)`.
   - Result: `outcome=OK declared>=5 executed=5 passed=5 failed=0` (`RC=0`)
   - Receipts: `rcpt_h1_priv_alias_interp_20261221` (`execution_mode=interpreter`), `rcpt_h1_priv_alias_jit_20261221` (`execution_mode=jit`)
4. **Regression / false-positive smoke checks (rebuilt seed binary):**
   - `test/01_unit/lib/database/sdn_overwide_row_roundtrip_spec.spl --mode=interpreter`: `4/4 PASS` (`RC=0`)
   - `src/app/mcp/main.spl --help`: `RC=0` (clean usage output, zero visibility errors)
   - `check src/app/mcp` (215 files): timed out at 120s (`RC=124`) during chunk check on the seed interpreter; zero visibility errors emitted.
   - `test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter`: `4 passed, 12 failed` (`RC=1`) — all 12 failures are missing prebuilt `bin/simple_mcp_server` (`status=127`), zero visibility errors.
