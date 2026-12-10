# Bug Shard: `undeclared_imported_symbols_census`

**Status:** `open` (P2) — staged enforcement active; default-on hard error waits on repo census burn-down.  
**Canonical census narrative:** [undeclared_imported_symbols_census.md](../undeclared_imported_symbols_census.md)  
**Shard DB:** [undeclared_imported_symbols_census.sdn](undeclared_imported_symbols_census.sdn)

## Enforcement & Instruments

1. **HIR lowering (`src/compiler/20.hir/`)**:
   - `[W-HIR-UNDECL-IMPORT-001]` / `[E-HIR-UNDECL-IMPORT-001]` in `module_import_registration.spl`
   - `[W-HIR-UNDECL-IMPORT-002]` / `[E-HIR-UNDECL-IMPORT-002]` in `types.spl` (`lower_named_kind`)
2. **Semantic resolution (`src/compiler/35.semantics/resolve.spl`)**:
   - `MethodResolver.resolve_module_imports` populates `HirImportItem.resolved` for valid direct, aliased, module-alias, and `export use` re-exported imports while preserving glob (`use mod.*` / `*`), whole-module (`use mod`), `prelude`/`std.prelude`/`core.prelude`, and builtin primitive/container spellings.
   - Flags unresolved braced imports (including locally shadowed ones) with `[W-SEM-UNDECL-IMPORT-001]` by default (recorded on `MethodResolver.warnings` / `resolve_methods_warnings_owner`) and `[E-SEM-UNDECL-IMPORT-001]` hard errors under `SIMPLE_STRICT_IMPORTS=1`, `SIMPLE_STRICT_USE=1`, `resolve_methods_strict_imports(...)`, or `check_undeclared_imports(..., ImportResolutionPolicy.StrictError)`.
   - `resolve_methods_quiet` preserves its 0-error invariant.
3. **Reproducible Census Script (`scripts/audit/undeclared-imported-symbols-census.shs`)**:
   - Replaces the lost ephemeral `scratchpad/undecl_census/census.py`.
   - Modes: `--selftest`, `--summary`, `--tsv`, `--check [--max-entries N]`.

## Measured Census (2026-12-09)

Measured by `sh scripts/audit/undeclared-imported-symbols-census.shs --summary` across `50,594` owned `.spl` files (`src/` + `test/`):

| Bucket | `src/` | `test/` | Total (deduped) |
|---|---:|---:|---:|
| `CONCEALED` (module missing) | 188 | 1,607 | 1,795 |
| `LIVE-AND-BROKEN` (module resolves; symbol unused/declared nowhere, referenced in body) | 169 | 392 | 561 |
| `DEAD-AND-HARMLESS` (module resolves; declared nowhere, unreferenced in body) | 80 | 65 | 145 |
| **Total** | **437** | **2,064** | **2,501** |

- Distinct undeclared names: `1,733`
- Importing files affected: `621`

## Unit Verification

- `test/01_unit/compiler/semantics/undeclared_imported_symbols_spec.spl`: 6/6 PASS (`--mode=interpreter --no-session-daemon`)
- `test/01_unit/compiler/20.hir/undeclared_imported_symbol_type_enforcement_spec.spl`: 5/5 PASS (`--mode=interpreter --no-session-daemon`)
- `test/01_unit/compiler/semantics/resolve_methods_quiet_typed_spec.spl`: 4/4 PASS (`--mode=interpreter --no-session-daemon`)
- `test/01_unit/compiler/semantics/nested_method_resolution_transport_spec.spl`: 1/1 PASS (`--mode=interpreter --no-session-daemon`)
