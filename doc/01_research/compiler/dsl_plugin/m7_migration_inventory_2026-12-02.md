# DSL Plugin Plan — M7 Declared-Owner & Compatibility Migration Inventory (2026-12-02)

Scope: Milestone M7 of `doc/03_plan/compiler/frontend/dsl_frontend_backend_plugin_plan.md` (§16 & §M7), closing baseline gaps inventoried in `doc/01_research/compiler/dsl_plugin/m0_inventory_2026-12-01.md`.

## 1. Declared Owner & Source Profile Mapping

Authoritative table: `src/compiler/00.common/extension_sdk/dsl_profile_catalog.spl` (`dsl_profile_descriptors_v1()`), indexed into `SessionBlockCatalog` (`default_declared_session_catalog()` in `src/compiler/15.blocks/blocks/session_catalog.spl`).

| Profile ID | Aliases / Exts | Grammar | Level | Owner Module | Legacy Compat |
|---|---|---|---|---|---|
| `simple.lang.simple` | `.spl`, `.simple`, `.sscript` | `simple` | `E0` | `compiler.frontend.core.parser` | no |
| `simple.lang.sdn` | `.sdn` | `sdn` | `E4` | `compiler.frontend.passive_sdn_profile` | no |
| `simple.domain.math` | `m{}` | `foreign` | `E4` | `compiler.blocks.builtin_blocks_math` | yes (`m{}`) |
| `simple.domain.math.loss` | `loss{}` | `foreign` | `E4` | `compiler.blocks.builtin_blocks_math` | yes (`loss{}`) |
| `simple.domain.math.nograd` | `nograd{}` | `foreign` | `E4` | `compiler.blocks.builtin_blocks_math` | yes (`nograd{}`) |
| `simple.domain.shell` | `sh{}` | `foreign` | `E4` | `compiler.blocks.builtin_blocks_shell` | no |
| `simple.lang.shs` | `.shs` | `foreign` | `E4` | `os.apps.shell.shell_script` | yes (`.shs`, stale `.ssh` resolved) |
| `simple.domain.sql` | `sql{}`, `.sql` | `foreign` | `E4` | `compiler.blocks.builtin_blocks_sql` | no |
| `simple.domain.regex` | `re{}` | `foreign` | `E4` | `compiler.blocks.builtin_blocks_data` | no |
| `simple.domain.json` | `json{}`, `.json` | `foreign` | `E4` | `compiler.blocks.builtin_blocks_data` | yes (`json{}`) |
| `simple.domain.markdown` | `md{}`, `.md` | `foreign` | `E4` | `compiler.blocks.builtin_blocks_shell` | no |
| `simple.domain.ui` | `ui{}` | `simple` | `E1` | `compiler.blocks.builtin_blocks_ui` | no |
| `simple.lang.sui` | `.sui` | `foreign` | `E4` | `app.web.main` | yes (`.sui`) |
| `simple.lang.irdsl` | `.irdsl` | `foreign` | `E4` | `compiler.backend.irdsl.parser` | yes (`.irdsl`) |
| `simple.domain.schema` | `schema{}` | `foreign` | `E3` | `compiler.frontend.domain.schema_contract` | no |
| `simple.domain.style` | `style{}` | `foreign` | `E3` | `compiler.frontend.domain.style_theme` | no |
| `simple.domain.rtl` | `rtl{}` | `foreign` | `E3` | `compiler.frontend.domain.domain_hardening` | no |
| `simple.domain.music` | `music{}` | `foreign` | `E3` | `compiler.frontend.domain.domain_outline` | no |
| `simple.domain.bim` | `bim{}` | `foreign` | `E3` | `compiler.frontend.domain.domain_outline` | no |
| `simple.domain.cad` | `cad{}` | `foreign` | `E3` | `compiler.frontend.domain.domain_outline` | no |
| `simple.domain.city` | `city{}` | `foreign` | `E3` | `compiler.frontend.domain.domain_outline` | no |
| `simple.domain.html` | `html{}`, `.html` | `foreign` | `E3` | `compiler.frontend.core.region_kinds` | no |
| `simple.domain.graph` | `graph{}` | `foreign` | `E3` | `compiler.blocks.value` | no |
| `simple.domain.img` | `img{}` | `foreign` | `E3` | `compiler.frontend.core.region_kinds` | no |
| `simple.domain.lean` | `lean{}`, `.lean` | `foreign` | `E3` | `plugins.backend_lean` | no |
| `simple.meta.arch` | `arch{}` | `simple` | `E1` | `compiler.frontend.core.manifest_metadata_v1` | no |
| `simple.meta.config` | `config{}` | `simple` | `E1` | `compiler.frontend.core._ParserDecls.fn_struct_decls` | no |
| `simple.meta.metadata` | `metadata{}` | `simple` | `E1` | `compiler.frontend.core._ParserDecls.fn_struct_decls` | no |
| `simple.domain.aop_pointcut` | `pc{}` | `foreign` | `E2` | `compiler.frontend.core.aop_selector_identity_v1` | no |

## 2. Core & Tooling Migrations Completed

1. **`10.frontend/core/region_kinds.spl`**: Replaced hardcoded 19-branch custom-block, 3-branch metadata, and 8-branch domain-block tables with delegation to `dsl_profile_catalog`, while preserving `#13610`'s `match_region_header_kind_v1` delimiter/CamelCase boundary rules.
2. **`10.frontend/frontend.spl`**: Replaced hardcoded `["schema", ..., "rtl"]` and `source.contains(...)` lists in `frontend_domain_kind_for_line` and `frontend_may_have_domain_block` with `dsl_match_domain_block_line` and `dsl_source_may_have_domain_block`.
3. **`10.frontend/block_types.spl` -> `15.blocks/blocks/builtin_blocks_math.spl`**: Moved `lexerconfig_math`, `SyntaxFeatures.math`, `SyntaxFeatures.loss`, `SyntaxFeatures.nograd`, `syntaxfeatures_math`, `syntaxfeatures_loss`, `syntaxfeatures_nograd` out of core frontend `block_types.spl` into the math provider (`builtin_blocks_math.spl`), and removed dangling math re-exports from `15.blocks/blocks.spl`.
4. **`10.frontend/treesitter/outline_lexer.spl` & `15.blocks/blocks/session_catalog.spl`**: Preserved `#13603`'s `SessionBlockCatalog` consumer (`has_catalog`/`catalog`, `SessionBlockBinding`, `treesitter_with_catalog`, `treesitter_with_fast_mode_catalog`, domain-free `SessionBlockCatalog.empty`) with lazy `block_registry` loading, and layered `source_profiles` / `register_declared_profile` / `default_declared_session_catalog` on `SessionBlockCatalog`.
5. **`10.frontend/domain/{domain_outline,domain_hardening}.spl`**: Derived `DomainSymbolProvider.for_kind`, `is_model_kind`, and `DomainKindRegistry` metadata from `dsl_profile_for_domain_kind`.
6. **`90.tools/fix/rules/impl_/lint_str_brace.spl`**: Replaced `is_custom_block_kind(kind) or kind == "pc"` with `is_str_brace_block_kind(kind)` backed by `dsl_profile_catalog`.
7. **`99.loader/module_resolver/types.spl`**: Added `get_source_profile_for_extension`, `is_compat_source_extension`, and `resolve_extension_mode_via_profile` backed by `dsl_profile_catalog` while keeping `EXTENSION_CONFIGS` aligned with `types.rs`.
8. **`app/cli/query_outline.spl` & `app/cli/_QueryVisibility/query_commands.spl`**: Route `_domain_block_kind` / `domain_block_kind` through `region_kinds.match_region_header_kind_v1` backed by `dsl_profile_catalog`.
