# Simple specifications and acceptance tests

Use the guides for the supported language surface and the specification manuals for the behaviors that individual tests cover.

| Topic | Language guide | Specification or fixture |
| --- | --- | --- |
| Syntax and grammar | [Quick reference](../07_guide/quick_reference/syntax_quick_reference.md) · [Syntax guide](../07_guide/language/syntax.md) | [Simple grammar](01_unit/compiler/parser/grammar_simple_spec.md) |
| Types and inference | [Type system guide](../07_guide/language/type_system.md) | [Type system](01_unit/compiler/types/type_system_spec.md) · [Type inference](01_unit/compiler/types/type_inference_spec.md) |
| Trait default methods | [Syntax guide](../07_guide/language/syntax.md#default-trait-methods) | [Trait default dispatch SSpec](../../test/01_unit/compiler/traits/default_trait_dispatch_spec.spl) |
| Optional access | [Quick reference](../07_guide/quick_reference/syntax_quick_reference.md#nested-optional-access) | [Safe navigation SSpec](../../test/01_unit/compiler/hir/optional_chain_desugar_spec.spl) |
| Pattern guards | [Quick reference](../07_guide/quick_reference/syntax_quick_reference.md#pattern-guards) | [Pattern guard SSpec](../../test/03_system/feature/usage/guard_clause_spec.spl) |
| Set literals | [Quick reference](../07_guide/quick_reference/syntax_quick_reference.md#sets) | [Set literal specification](03_system/feature/usage/set_literal_spec.md) |
| Nominal types and units | [Units guide](../07_guide/language/units.md) | [Unit registry](01_unit/compiler/types/units_newunit_registry_spec.md) |
| Module imports | [Module system](../07_guide/language/module_system.md) | [Import syntax](02_integration/compiler/import_syntax_spec.md) |
| Lazy imports | [Quick reference](../07_guide/quick_reference/syntax_quick_reference.md#lazy-imports-use-lazy) | [Interpreter first-use fixture](../../test/01_unit/compiler/95.interp/use_lazy_first_use_spec.spl) |
| Ownership | [Strict no-GC ownership guide](../07_guide/compiler/strict_nogc_ownership_gate.md) | [Interpreter ownership preflight](02_integration/compiler/ownership/hir_ownership_preflight_spec.md) |
| Checked text literals | [Quick reference](../07_guide/quick_reference/syntax_quick_reference.md#typed-string-literals) · [Syntax guide](../07_guide/language/syntax.md#checked-text-literals-and-attribute-tags) | [Checked text literals](03_system/language/policy/checked_text_literals_spec.md) · [Executable SSpec](../../test/03_system/language/policy/checked_text_literals_spec.spl) |

The [executable test tree](../../test/README.md) owns SSpec scenario source. The generated manuals in this directory mirror the test tree by level, including [unit](01_unit), [integration](02_integration), [system](03_system), [smoke](04_smoke), and [performance](05_perf). [Formal verification artifacts](00_formal_verification) describe the specific models and claims they check.

The [reviewed example inventory](../../config/traceability/language-reference-examples.sdn)
lists 49 authored examples from the quick reference, syntax guide, and type
system guide. Run the [focused interpreter command](../03_plan/language/language_reference_acceptance_completion.md#markdown-extraction-measurement)
in a clean candidate checkout with its admitted full CLI. The lane requires
a fresh passing receipt for each listed example on that interpreter.

The [generated index](INDEX.md) lists the input specs from one `spipe-docgen` invocation. Run the corresponding `.spl` spec or Markdown doctest through the [test runner](../07_guide/infra/testing.md) for an execution verdict. Follow the [traceability guide](../07_guide/infra/traceability_enforcement.md) to audit requirement links and evidence.
