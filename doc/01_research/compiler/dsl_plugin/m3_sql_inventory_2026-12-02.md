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
