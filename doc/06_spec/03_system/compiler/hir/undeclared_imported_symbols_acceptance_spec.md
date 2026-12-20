# Undeclared Imported Symbols Acceptance Specification

> Verifies end-to-end staged enforcement for bug `undeclared_imported_symbols_census`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Undeclared Imported Symbols Acceptance Specification

Verifies end-to-end staged enforcement for bug `undeclared_imported_symbols_census`

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/03_system/compiler/hir/undeclared_imported_symbols_acceptance_spec.spl` |
| Updated | 2026-12-13 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Verifies end-to-end staged enforcement for bug `undeclared_imported_symbols_census`
across HIR import registration (`module_import_registration.spl`), HIR type lowering
(`src/compiler/20.hir/hir_lowering/types.spl`), and semantic import resolution
(`src/compiler/35.semantics/resolve.spl`).

Audience: compiler engineers maintaining self-hosted import resolution and
release-qualification acceptance evidence.

## Operator workflow
1. In default mode (`SIMPLE_STRICT_IMPORTS` unset), undeclared braced imports emit
   recorded warnings (`[W-HIR-UNDECL-IMPORT-001]`, `[W-HIR-UNDECL-IMPORT-002]`,
   `[W-SEM-UNDECL-IMPORT-001]`) while preserving non-fatal recovery for staged
   repo-wide burn-down.
2. Under `SIMPLE_STRICT_IMPORTS=1`, the same imports fail closed with hard errors
   (`[E-HIR-UNDECL-IMPORT-001]`, `[E-HIR-UNDECL-IMPORT-002]`,
   `[E-SEM-UNDECL-IMPORT-001]`) and `HirTypeKind.Error`.
3. Valid direct/aliased imports, local shadowing declarations, and module-boundary
   resets stay warning-free and error-free even in strict mode.

## Compatibility and limitations
Staged default-warning mode remains active repo-wide while remaining Stage II
`src/lib`, `src/app`, and `src/os` undeclared-import clusters burn down;
`src/compiler/` resolved-module imports are cleaned in Stage I.

## Scenarios

### Acceptance: undeclared imported symbols staged enforcement

#### emits W-HIR-UNDECL-IMPORT-002 in default mode and E-HIR-UNDECL-IMPORT-002 under SIMPLE_STRICT_IMPORTS=1

- Lower a fallback type name from an undeclared import in default mode
   - Expected: type_kind_label(warn_kind) equals `Any`
   - Expected: warn_lowering.diagnostic_messages.len() equals `1`
   - Expected: warn_lowering.diagnostic_recovered[0] is true
- Re-lower the same undeclared import under SIMPLE_STRICT_IMPORTS=1
   - Expected: type_kind_label(strict_t) equals `Error`
   - Expected: type_kind_label(strict_i) equals `Error`
   - Expected: strict_lowering.diagnostic_messages.len() equals `2`
   - Expected: strict_lowering.diagnostic_recovered[0] is false
   - Expected: strict_lowering.diagnostic_recovered[1] is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req undeclared_imported_symbols_census
step("Lower a fallback type name from an undeclared import in default mode")
env_set_process("SIMPLE_STRICT_IMPORTS", "")
var warn_lowering = HirLowering.with_filename("acc_undecl_warn.spl")
warn_lowering.begin_module("acc_undecl_warn.spl")
warn_lowering.record_undeclared_import("T", "fake.provider.T")
val warn_kind = warn_lowering.lower_named_kind("T", [], Span.empty())
expect(type_kind_label(warn_kind)).to_equal("Any")
expect(warn_lowering.diagnostic_messages.len()).to_equal(1)
expect(warn_lowering.diagnostic_messages[0]).to_contain("[W-HIR-UNDECL-IMPORT-002]")
expect(warn_lowering.diagnostic_messages[0]).to_contain("fake.provider.T")
expect(warn_lowering.diagnostic_recovered[0]).to_equal(true)

step("Re-lower the same undeclared import under SIMPLE_STRICT_IMPORTS=1")
env_set_process("SIMPLE_STRICT_IMPORTS", "1")
var strict_lowering = HirLowering.with_filename("acc_undecl_strict.spl")
strict_lowering.begin_module("acc_undecl_strict.spl")
strict_lowering.record_undeclared_import("T", "fake.provider.T")
strict_lowering.record_undeclared_import("Int", "fake.provider.Int")
val strict_t = strict_lowering.lower_named_kind("T", [], Span.empty())
val strict_i = strict_lowering.lower_named_kind("Int", [], Span.empty())
env_set_process("SIMPLE_STRICT_IMPORTS", "")
expect(type_kind_label(strict_t)).to_equal("Error")
expect(type_kind_label(strict_i)).to_equal("Error")
expect(strict_lowering.diagnostic_messages.len()).to_equal(2)
expect(strict_lowering.diagnostic_messages[0]).to_contain("[E-HIR-UNDECL-IMPORT-002]")
expect(strict_lowering.diagnostic_messages[1]).to_contain("[E-HIR-UNDECL-IMPORT-002]")
expect(strict_lowering.diagnostic_recovered[0]).to_equal(false)
expect(strict_lowering.diagnostic_recovered[1]).to_equal(false)
```

</details>

#### attributes unresolved non-fallback imported types to their undeclared import origin

- Lower a non-fallback undeclared imported type GhostType in default mode
   - Expected: type_kind_label(kind) equals `Error`
   - Expected: lowering.errors.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req undeclared_imported_symbols_census
step("Lower a non-fallback undeclared imported type GhostType in default mode")
env_set_process("SIMPLE_STRICT_IMPORTS", "")
var lowering = HirLowering.with_filename("acc_undecl_origin.spl")
lowering.begin_module("acc_undecl_origin.spl")
lowering.record_undeclared_import("GhostType", "missing.provider.GhostType")
val kind = lowering.lower_named_kind("GhostType", [], Span.empty())
expect(type_kind_label(kind)).to_equal("Error")
expect(lowering.errors.len()).to_equal(1)
expect(lowering.errors[0].message).to_contain("unresolved type: GhostType")
expect(lowering.errors[0].message).to_contain("missing.provider.GhostType")
```

</details>

#### preserves local declaration precedence and module isolation under strict mode

- Define local struct T shadowing an undeclared import and lower under SIMPLE_STRICT_IMPORTS=1
   - Expected: type_kind_label(shadowed_kind) equals `Named`
   - Expected: lowering.diagnostic_messages.len() equals `0`
- Reset state across begin_module so undeclared imports from module A do not leak to module B
   - Expected: type_kind_label(fresh_kind) equals `Any`
   - Expected: lowering.diagnostic_messages.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req undeclared_imported_symbols_census
step("Define local struct T shadowing an undeclared import and lower under SIMPLE_STRICT_IMPORTS=1")
env_set_process("SIMPLE_STRICT_IMPORTS", "1")
var lowering = HirLowering.with_filename("acc_local_wins.spl")
lowering.begin_module("acc_local_wins.spl")
lowering.record_undeclared_import("T", "fake.provider.T")
val _sym = lowering.symbols.define("T", SymbolKind.Struct, nil, Span.empty(), Visibility.Public, false, Some("acc_local_wins.spl"))
val shadowed_kind = lowering.lower_named_kind("T", [], Span.empty())
expect(type_kind_label(shadowed_kind)).to_equal("Named")
expect(lowering.diagnostic_messages.len()).to_equal(0)

step("Reset state across begin_module so undeclared imports from module A do not leak to module B")
lowering.begin_module("acc_next_module.spl")
val fresh_kind = lowering.lower_named_kind("T", [], Span.empty())
env_set_process("SIMPLE_STRICT_IMPORTS", "")
expect(type_kind_label(fresh_kind)).to_equal("Any")
expect(lowering.diagnostic_messages.len()).to_equal(0)
```

</details>

#### flags parsed and HIR-lowered undeclared imports end-to-end in semantic resolution

- Parse and lower source containing use missing.provider braced ghost_symbol
- Verify default semantic resolution records W-SEM-UNDECL-IMPORT-001 without hard errors
   - Expected: warn_errors.len() equals `0`
   - Expected: resolve_methods_warnings_owner.len() equals `1`
- Verify strict semantic resolution promotes the diagnostic to E-SEM-UNDECL-IMPORT-001
   - Expected: strict_errors.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req undeclared_imported_symbols_census
step("Parse and lower source containing use missing.provider braced ghost_symbol")
env_set_process("SIMPLE_STRICT_IMPORTS", "")
val src = "use missing.provider.\{ghost_symbol\}\nfn main() -> i64:\n    0\n"
val parsed = parse_full_frontend(src, "acc_e2e_undecl.spl", "acc_e2e_undecl", Logger(level: 0))
val hir = HirLowering.with_filename("acc_e2e_undecl.spl").lower_module(parsed)

step("Verify default semantic resolution records W-SEM-UNDECL-IMPORT-001 without hard errors")
val (_warn_hir, warn_errors) = resolve_methods(hir)
expect(warn_errors.len()).to_equal(0)
expect(resolve_methods_warnings_owner.len()).to_equal(1)
expect(resolve_methods_warnings_owner[0].message).to_contain("[W-SEM-UNDECL-IMPORT-001]")
expect(resolve_methods_warnings_owner[0].message).to_contain("ghost_symbol")

step("Verify strict semantic resolution promotes the diagnostic to E-SEM-UNDECL-IMPORT-001")
val (_strict_hir, strict_errors) = resolve_methods_strict_imports(hir)
expect(strict_errors.len()).to_equal(1)
expect(strict_errors[0].message).to_contain("[E-SEM-UNDECL-IMPORT-001]")
expect(strict_errors[0].message).to_contain("ghost_symbol")
expect(strict_errors[0].message).to_contain("missing.provider")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
