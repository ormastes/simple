# M4 UI Semantic Provider Inventory (2026-12-02)

Plan: `doc/03_plan/compiler/frontend/dsl_frontend_backend_plugin_plan.md` §M4.
Exit: one parser path serves both ordinary Simple UI API and `ui{...}`; no plugin parse duplication; required domain errors appear in compiler and full LSP analysis.

## How `ui{...}` is handled today
- `10.frontend/core/region_kinds.spl`: `"ui"` is listed in both `is_custom_block_kind` (expression `ui{...}`) and `is_domain_block_kind` (module-level `ui{...}`).
- `10.frontend/core/_ParserPrimary/primary_expr.spl` (591-617): parses adjacent `ui{...}` via `parse_raw_braced_payload("ui")` into `expr_custom_block("ui", raw_payload, 0)` (span 0).
- `10.frontend/core/_ParserDecls/enum_module_body.spl` (1913-1915) & `fn_struct_decls.spl` (287-335): parses top-level `ui{...}` via `parse_raw_domain_block_payload("ui")` into `__domain_block("ui", payload)` -> `DomainBlock(kind: "ui", payload, context: "module", span)` in `_FlatAstBridge/module_assembly.spl` (920-925).
- `10.frontend/frontend.spl` (87-112): `frontend_domain_kind_for_line` / `frontend_extract_domain_blocks` also lists `"ui"` as a module domain line matcher.
- `10.frontend/_FlatAstBridge/convert_nodes.spl` (1471-1475): lowers `EXPR_CUSTOM_BLOCK` to `ExprKind.CustomBlock(kind, BlockValue.Raw(payload))`.
- `20.hir/hir_lowering/_Expressions/expression_core.spl` (2448-2449): lowers `ExprKind.CustomBlock(kind, value)` directly to `HirExprKind.CustomBlock(kind, value)`. `20.hir/hir_lowering/_Items/module_declarations_bootstrap.spl` (605-606) lowers `DomainBlock` to `HirDomainBlock`. Neither lowers or validates UI structure.
- `15.blocks/`: no `UiBlockDef` exists. `default_composition.spl` registers only `m`, `loss`, `nograd`, `sh`, `sql`, `re`, `json`, `md`. `10.frontend/domain/domain_hardening.spl` and `domain_outline.spl` handle `"style"`, not `"ui"`.
- `src/compiler_rust/`: not touched.

## Ordinary Simple UI API (`src/lib/common/ui/**`)
- `src/lib/common/ui/widget_kind.spl`: defines `WidgetKind` (43 wire tags: `"panel"`, `"text"`, `"button"`, `"label"`, `"input"`, `"checkbox"`, `"dropdown"`, `"list"`, `"table"`, `"progress"`, `"menubar"`, `"statusbar"`, `"tabs"`, `"card"`, `"dialog"`, etc.) and `LayoutKind` (`"vbox"`, `"hbox"`, `"grid"`, `"fixed"`).
- `src/lib/common/ui/builder.spl`: provides pure-Simple builder functions returning `WidgetNode` (`column`, `row`, `grid_layout`, `panel`, `text_widget`, `label`, `text_input`, `button`, `checkbox`, `dropdown`, plus `menubar`, `statusbar`, etc.). Note: `element(tag, properties, children)` from plan §6.3/§8.3 is not yet defined in `src/lib/common/ui/`.
- `src/lib/common/ui/widget.spl` & `widget_store_ops.spl`: `WidgetNode`, `UITree`, `WidgetProp`, `parse_widget_kind`, `parse_layout_kind`.
- `src/lib/common/ui/style_ui_authoring.spl`: `UiSurface`, `UiWidgetBinding`, `ui_surface`, `ui_widget_binding`, `ui_surface_add_widget` (style-ref validation only; no tag/property/child rules).
- `src/lib/common/ui/parse/sdn_tree.spl`: parses `.ui.sdn` into `UITree` via a flat key-value parser; does not validate tag/property/child constraints against a rule schema.

## Where diagnostics, hover, and completions live
- Compiler diagnostics: `00.common/diagnostics/` (`Span`, `Diagnostic`), `15.blocks/blocks/context.spl` (`BlockError`, `BlockDiagnostic`), `15.blocks/blocks/definition.spl` (`BlockDefinition.validate`, `.completions`, `.hover`), `35.semantics/resolve.spl` (passes `HirExprKind.CustomBlock` through unchanged).
- CLI/LSP query engine: `src/app/cli/query_engine.spl` (`engine_hover_lines`, `engine_completions_lines`, outline-based) invoked by `src/app/lsp/lsp_query.spl` and in-process by `src/app/simple_lsp_mcp/lsp_query_inproc.spl`.
- Structured LSP diagnostics: `src/app/simple_lsp_mcp/lsp_diagnostics_structured_v1.spl` wraps compiler `check` output (`src/app/cli/check_entry.spl`); `15.blocks` `BlockDefinition` hooks are not yet wired into `query_engine.spl` or `check_entry.spl` for `ui{...}`.

## M4 implementation gap
- No SDN UI schema/rule file defining allowed tags, property types/required flags, and child constraints.
- No shared UI semantic validator reusing `10.frontend` (`parse_and_build_module` / flat AST) for both ordinary Simple UI calls and `ui{...}` payloads.
- No resolved-identity binding surviving `use ... as alias` and local shadowing (`RULE-01`), no capture-vs-validation-only split (`SEM-02`), and no schema-derived hover/completion metadata (`LSP-06`).
