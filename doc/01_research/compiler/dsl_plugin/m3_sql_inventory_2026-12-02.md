# M3 SQL provider inventory (2026-12-02)

Plan: `doc/03_plan/compiler/frontend/dsl_frontend_backend_plugin_plan.md` M3.
Exit: block and file fixtures give equivalent normalized results; ordinary programs load no SQL provider.

## Inline `sql{...}` today (before this slice)
- `SqlBlockDef` (`src/compiler/15.blocks/blocks/builtin_blocks_data.spl`): `lexer_mode` Raw; `parse_payload` trims,
  rejects empty, calls `parse_sql_query`, returns `BlockValue.Sql(SqlQuery)`.
- `parse_sql_query` (`builtin_blocks_helpers.spl`) was a stub: `raw` + leading-keyword `SqlKind`; `tables`, `columns`,
  `params` always `[]`. No SQL parsing, no diagnostics (only an "injection pattern" substring check in `validate`).
- Framing is not SQL-aware here: `--` comments and quotes (a `}` inside `'...'`) are the generic raw-region lexer's job
  (`10.frontend/core/region_kinds.spl` lists "sql" as a region kind); the block never sees them.
- The Rust seed has a separate `src/compiler_rust/compiler/src/blocks/sql.rs` (not touched).

## External `.sql` entry
- None. `git grep` of `"sql"` / `.sql"` in `src/compiler` (99.loader, module resolver, extension tables) finds no
  `.sql` source-entry handling; only block keyword registration and tree-sitter injection queries.

## Laziness
- `default_composition.spl` constructs `SqlBlockDef.new()` eagerly for every program (as it does Regex/Json/etc.).
  The block def itself is cheap, but with this slice it now imports `sql_query_profile` (and so the embedded
  `sql_parser`) at module load. Ordinary programs therefore still load the SQL provider; the M3 exit needs a
  lazy provider load (registry stub that resolves the profile on first `sql{` use / `.sql` entry).

## Embedded engine to reuse
- `src/lib/nogc_sync_mut/db/dbfs_engine/sql_parser.spl`: `sql_parse(text) -> Result<SqlStatement, text>`; supports
  SELECT/INSERT/UPDATE/DELETE/CREATE TABLE, `--` comments, `?` placeholders, `''` escapes; no `$N`/`:name`, no `/* */`.
  Its tokenizer silently accepts an unterminated quote.

## This slice
- `src/compiler/15.blocks/blocks/sql_query_profile.spl`: `sql_query_profile(source, origin_kind, origin)` and
  `sql_query_profile_file(path)` return `SqlProfileResult` (normalized text, `SqlQuery`, diagnostics, provenance).
  Normalization strips `--` comments, collapses whitespace outside quotes, drops trailing `;`, records `$N`/`:name`
  params, rewrites them to `?`, flags unterminated quotes, then validates via `sql_parse` for DML kinds.
- `SqlBlockDef.parse_payload` calls the profile; first diagnostic becomes `BlockError.parse`.
- Spec: `test/01_unit/compiler/blocks/sql_block_file_parity_spec.spl`.

## Remaining M3 slices
1. Lazy provider loading + canonical dependency recording (registry stub, no eager parser import).
2. Loader/import entry for `.sql` files (source-entry kind), unsupported-entry/ambiguity/missing-provider diagnostics.
3. Dialect/schema/parameter binding (tables/columns population, `/* */` comments, `$$`/E'' quoted forms).
4. Real spans in diagnostics (parser reports byte positions in normalized text only), LSP routing, extraction preview.

## Lazy provider loading: load semantics finding (2026-12-02)
"Load" = module import closure, resolved EAGERLY by default. An eager `use` loads and initializes the
whole module (and its own closure) when the `use` executes (`eval_decls.spl`
-> `load_module_selective`). The only deferral mechanism is `use lazy`:
- Pure-Simple interpreter: a lazy `DECL_USE` calls `register_deferred_module` and
  `module_loader_core.try_force_any_deferred_for` materializes it on the first unresolved lookup of an imported
  name (`module_loader_core.spl:144,182`). `module_is_loaded` exists but is file-private (not exported), so
  there is no public loaded-modules query a spec could call.
- Rust seed (the only spec seed available, `simple-local-20261126.exe`): `use lazy` is a no-op, it loads
  eagerly (`doc/08_tracking/bug/use_lazy_is_a_no_op_in_the_rust_seed_2026-09-12.md`, pinned by
  `test/01_unit/compiler/loader/lazy_use_equivalence_spec.spl`).
- Compiled/HIR paths resolve the import closure statically; `use lazy` does not shrink it.

Consequence: the M3 exit "ordinary programs load no SQL provider" cannot be proven (or delivered) on the seed,
so no code change was made; a stub landing without proof would be a fake.

Concrete design (for when a deferring lane + loaded-module query exist):
1. Move `SqlBlockDef` out of `builtin_blocks_data.spl` into `builtin_blocks_sql.spl` (new file, add to
   `source_inventory.lock`); drop it from `builtin_blocks_data` re-exports.
2. Add `LazySqlBlock` (implements `BlockDefinition`, `kind()` returns "sql" without touching the provider, every
   other trait method delegates to a `SqlBlockDef.new()` constructed on first call) in `default_composition.spl`,
   with `use lazy compiler.blocks.builtin_blocks_sql.{SqlBlockDef}`.
3. Remove the eager SQL re-exports in `15.blocks/__init__.spl:35`, `builtin.spl:13` and
   `builtin_blocks_defs.spl:23`, each of which re-pulls the module into every importer's closure.
4. Export a public `loaded_module_paths()` query (or counter) from `module_loader_core.spl`; spec asserts the
   `sql_query_profile` module is absent after an ordinary program and present after `sql{}`.
5. Prerequisite: seed-side deferral for `use lazy` (the bug above), else the spec cannot go green on the seed.
