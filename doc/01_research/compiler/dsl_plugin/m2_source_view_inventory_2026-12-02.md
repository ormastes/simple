# M2 Source-View & Passive SDN Inventory (2026-12-02)

Plan: `doc/03_plan/compiler/frontend/dsl_frontend_backend_plugin_plan.md` §6.4, §8.7, §9, §17 M2.
Tree: `origin/release/1.0.0` (branch `work/dsl-plugin-m2-sourceview`). All paths repo-relative.

## 1. Existing Simple parser & lexer entry points
- `src/compiler/10.frontend/core/parser.spl`:
  - `parser_init_with_path(source, path)` initializes `ParserState`, resets pools/registries, runs `_pp_preprocess_conditionals`, calls `lex_init_with_path`, advances first token.
  - `parse_module` / `parse_module_silent` / `parse_module_silent_checked` / `parse_module_file` parse whole modules into flat AST pools (`parse_module_body`).
- `src/compiler/10.frontend/core/parser_expr.spl`: `parse_expr() -> i64` (single flat expr; requires current token at expr start).
- `src/compiler/10.frontend/core/parser_stmts.spl`: `parse_block() -> [i64]` (expects `TOK_INDENT` or single-line stmt; flat-body check at :466), `parse_statement() -> i64`.
- `src/compiler/10.frontend/core/_ParserDecls/enum_module_body.spl`: `parse_module_body()` (module-level decl loop with forward-progress guard at :1674).
- `src/compiler/10.frontend/core/_ParserPrimary/primary_expr.spl`: :591-617 dispatches canonical `kind{...}` via `parse_raw_braced_payload` -> `expr_custom_block(kind, raw, 0)`.
- `src/compiler/10.frontend/core/frontend.spl`: `core_frontend_parse*` and `parser_provider_v1_admit/execute` run module parse + `expand_string_interpolations` + `transform_interpolated_placeholder_args` + `check_lock_level_order`.
- `src/compiler/10.frontend/core/capture_write_check.spl`: `capture_write_check_module()` walks `decl_count()` only; no expression/suite entry yet.
- `src/compiler/10.frontend/core/string_interpolation_expand.spl`: `parse_interpolation_fragment_at(inner, base_start, base_line, base_col)` sub-parses one trimmed expr via `lex_init_with_path` + `parse_expr()` and rebases flat spans (`flat_span_rebase_from` in `core/types.spl`). Note: calling `.trim()` and rebasing char offsets before `lex_source_byte_offset` does not generalize to suites or multibyte prefixes.
- `src/compiler/10.frontend/core/lexer.spl` & `lexer_struct.spl`: `CoreLexer` tracks `source_chars`, `indent_stack`, `paren_depth` (which suppresses `NEWLINE`/`INDENT`/`DEDENT` inside `(`, `[`, `{`), and `lex_source_byte_offset`/`lex_source_char_offset`.

## 2. AST bridge, block types, and dialect seam
- `src/compiler/10.frontend/_FlatAstBridge/module_assembly.spl`: `parse_and_build_module_scoped` and `parse_and_build_module_checked_reference_v1` (admits `LegacyReference`, rejects `@cfg`-rewritten source, runs interpolation/placeholder/capture-write/lock-level/desugar, calls `flat_ast_to_module`).
- `src/compiler/10.frontend/_FlatAstBridge/convert_nodes.spl`: `convert_flat_expr`, `convert_flat_stmt_in_list`, `flat_span_from_id`, `decl_span_for` (plus 3 `Span(...)` sites in `module_assembly.spl`: struct :644, const :894, import :1245).
- `src/compiler/10.frontend/block_types.spl`: `LexerMode`, `LexerConfig`, `SyntaxFeatures`, `TextSpan`, `PreLexInfo`, `Span` re-export. No source-view entry point.
- `src/compiler/10.frontend/parser/{partial,recovery}.spl`: `PartialTree`/`PartialNode` IDE recovery structs and mistake diagnostics; no sub-range parser.
- `src/compiler/15.blocks/blocks/{definition,session_catalog}.spl`: `BlockDefinition.parse_payload(payload, ctx)`, `SessionBlockCatalog`, `validate_capture_envelope` (frames braces/quotes/comments; does not invoke Simple parser with span mapping).
- `src/compiler/80.driver/parse_dialect_adapters_v1.spl` & `parse_result_provider_seam_v1.spl`: whole-source Simple (`PARSE_DIALECT_SIMPLE_V1`) and SDN (`PARSE_DIALECT_SDN_V1`) normalized-digest seam; no sub-range entry-rule (`Expression`/`Suite`/`Module`) or indentation-origin API.

## 3. Existing SDN parser & strict boundary
- `src/lib/common/sdn/parser.spl`: `parse`, `parse_with_issues`, `parse_with_spans_and_issues`, `parse_untrusted` (independent passive parser -> `SdnValue`, lenient recovery in `parse`).
- `src/lib/common/sdn/strict_v1.spl` & `strict_types_v1.spl`: `sdn_parse_strict_v1` / `sdn_parse_strict_bytes_v1` (UTF-8 check, byte/depth/node/row/cell/col budgets, no duplicate keys, no trailing content, finite floats, no tabs/bare CR; avoids `std.common.sdn.lexer.TokenKind` collision).
- `src/lib/common/sdn/schema.spl` & `value_limits_v1.spl`: `sdn_get_*` / `sdn_require_*` / `sdn_validate_value_limits_v1`. Gap: no passive-SDN profile admission check rejecting non-passive constructs (`${...}` eval markers, Simple decl keys like `fn foo():`, inline callback code, unknown schema fields/versions).

## 4. M2 implementation targets (reusing existing parser, zero second parser)
1. `capture_write_check_stmts` / `capture_write_check_expr` in `10.frontend/core/capture_write_check.spl`.
2. Scoped `flat_bridge_span_origin_enter/exit` across the 5 `Span(...)` constructors in `_FlatAstBridge`.
3. `10.frontend/source_view.spl`: `parse_simple_source_view_v1` (`Expression` / `Suite` / `Module`) with exact UTF-8 byte-range slicing (no `.trim()`/dedent), `indentation_origin` validation, non-bypassable core checks, and exact snapshot span mapping.
4. `10.frontend/passive_sdn_profile.spl`: strict passive SDN profile + source-view admission failing closed on non-passive constructs and schema/limit violations.
