# Local Research — Checked Text Literals and Typed Attribute Tags

**Date:** 2026-12-10
**Branch / Baseline:** `origin/release/1.0.0` (`e9f42912c2a`)
**Source Decision Plan:** [checked_text_literals_and_tags.md](../../03_plan/language/checked_text_literals_and_tags.md)
**Language Amendment:** [syntax.md](../../07_guide/language/syntax.md#checked-text-literals-and-attribute-tags)

---

## 1. Existing Compiler, Stdlib, and Tooling Inventory

| Component / File | Observed State on `release/1.0.0` (`e9f42912c2a`) | Impact on Implementation |
|---|---|---|
| `src/compiler/10.frontend/core/_ParserPrimary/primary_expr.spl` | Handles `_path` explicitly (`lex_token_start_get() == str_end` adjacency, rejects triple quotes and `{...}` interpolation, lowers to `Path(path: ...)`). Any other `str_suffix` emits `expr_suffixed_string(str_text, str_suffix, 0)`. | Preserve `_path` and `LazyPathTemplate` semantics intact; extend checked text literal handling for `_ip`, `_ipv4`, `_ipv6`, `_file`, and registry-bound checked text suffixes with pre-DCE validation and UTF-8 span mapping. |
| `src/compiler/10.frontend/_FlatAstBridge/convert_nodes.spl` | `EXPR_SUFFIXED_LIT` with `extra == 2` emits `LazyPathTemplate.new(...)` for `path` and falls back to `ExprKind.Cast(StringLit, TypeKind.Named(string_suffix, []))` for other suffixes. | Resolve checked text suffixes through `SuffixRegistry` (`Resolved` / `Unbound` / `Ambiguous`) and lower valid pilot constants directly to typed constant expressions (`IpAddr.V4(...)`, `IpAddr.V6(...)`, `Ipv4Addr`, `Ipv6Addr`, `Path`) without runtime parsing. |
| `src/compiler/00.common/suffix_registry.spl` & `src/compiler/90.tools/suffix_registry.spl` | `SuffixEntry` stores `(suffix, type_name, value_type, module_path, is_public)`. `resolve()` returns first match; `conflicts_list` tracks duplicates but `resolve_visible` does not surface ambiguity. | Add `input_kind`, `admits_raw`, `admits_multiline`, `grammar_version`, `validator_id`, `const_repr_kind`, plus `resolve_checked_visible` returning `Resolved` / `Unbound` / `Ambiguous(owners)` and deterministic cache key builder. |
| `src/lib/common/net/addr.spl` | Defines `Ipv4Addr(octets: [u8])`, `Ipv6Addr(octets: [u8])`, `IpAddr` (`V4(Ipv4Addr)`, `V6(Ipv6Addr)`), `AsNumber`. Has `from_bytes`, `from_u32`, `from_halves`, `to_u32`, `ip_addr_to_bytes`, but no `.parse()` API. | Add `IpParseErr` and pure, bounded, host-I/O-free `Ipv4Addr.parse`, `Ipv6Addr.parse`, `IpAddr.parse` shared by both compile-time checked literal validation and runtime parsing. |
| `src/compiler/00.common/_Attributes/layout_attrs.spl` | `parse_layout_attrs` reads `@repr` via `extract_string_arg(attr.args[0])` only (ignoring bare `Ident("C")`, `"packed"`, `"transparent"`). | Introduce typed `extract_tag_arg` supporting bare `Ident` and legacy quoted `StringLit` through the same closed-domain lookup, plus closed/extensible/free-text validation and `@target` catalog checks. |
| `src/compiler/00.common/_Attributes/decl_attrs.spl` | `parse_export_attrs` reads `@export` ABI via `extract_string_arg` (with `name:` kwarg as free text). `parse_optimization_req` reads `@must`/`@prefer`/`@error_not`/`@warn_not` via `extract_string_arg`. | Route tag positions through `extract_tag_arg` so bare `@export(C)`, `@must(simd)`, `@prefer(avx512)` work identically to quoted forms while `name: "sym"` stays free text. |
| `src/compiler/10.frontend/_FlatAstBridge/module_assembly.spl` & `convert_nodes.spl` | `bridge_common_layout_or_policy_attr` forwards `@repr`, `@packed`, `@align`, etc. `parser_pending_asm_placement` forwards `export`, `align`, `section`, etc. `decorator_check.spl` tracks known decorator spellings. | Register `target`, `plugin_meta`, `metadata` as known decorators and preserve bare vs quoted spelling / tag diagnostics cleanly. |
| `src/compiler/35.semantics/lint/sffi_lint.spl` & `mdsoc_plus_ecs_advisory.spl` | `mdsoc_plus_ecs_advisory.spl` checks `prev_trimmed.contains("@repr(\"C\")")` literally; `sffi_lint.spl` messages reference `@repr("C")` / `@export("C")`. | Update both to recognize bare `@repr(C)` and `@export(C)` alongside legacy quoted forms. |
| `src/compiler/90.tools/lint/` & `config/policy/diagnostic_policy.sdn` | `StaticLintRule` table in `static_rules.spl`; `lint_policy_rule_ids` in `config_and_model.spl`; scheduled rule table in `diagnostic_policy.sdn` (ASCII-only). | Register `SPL-TAG-001` (`quoted_attribute_tag` with EasyFix), `E_INVALID_LITERAL_FORMAT`, `E_UNKNOWN_TAG`, `E_UNSUPPORTED_TARGET_FEATURE`, `W_UNKNOWN_TAG`. |

---

## 2. Quoted Attribute Tag Census on `origin/release/1.0.0` (`e9f42912c2a`)

- `@repr("...")` in `src/`: **162** occurrences (including doc comments and code annotations across `src/compiler/`, `src/lib/`, `src/os/`).
- `@repr("...")` in `test/`: **12** occurrences.
- `@export("C"...)` in `src/`: **727** occurrences (across `src/app/`, `src/compiler/`, `src/lib/`, `src/os/`, `src/plugins/`, `src/runtime/`).
- `@export("C"...)` in `test/`: **42** occurrences.
- `@target("...")` in `src/`: **0** occurrences (`@target` bare/quoted check added cleanly).

---

## 3. Carbon Pack & Slim-Core Closure Impact

- **Carbon Library Packs (`config/build/carbon_lib_packs.sdn`):**
  - `simple_common` (`1.19.0`): `src/lib/common/net/addr.spl` (`IpParseErr`, `Ipv4Addr.parse`, `Ipv6Addr.parse`, `IpAddr.parse`).
  - `compiler_front` (`1.11.0`): `00.common/suffix_registry.spl`, `00.common/_Attributes/*`, `10.frontend/*`.
  - `compiler_hir` (`1.12.0`): `35.semantics/lint/*`.
  - `compiler_codegen` (`1.10.0`): `90.tools/suffix_registry.spl`, `90.tools/lint/*`.
  - `compiler_driver` (`1.26.0`): `80.driver/*` (`--check-literals` / lint integration).
- **Slim-Core Ratchet (`test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`):**
  - `src/app/cli/main.spl` closure ceiling is `1669`; `default_composition.spl` closure ceiling is `26`.
  - Keeping new checked-literal and tag helpers inside existing `00.common`, `10.frontend`, and `35.semantics` modules guarantees **0 closure module growth** on `cli/main.spl` and `default_composition.spl`.
