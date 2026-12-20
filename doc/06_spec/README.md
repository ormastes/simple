# Simple specifications and acceptance tests

Use the guides for the supported language surface and the specification manuals for the behaviors that individual tests cover.

| Topic | Language guide | Specification manual |
| --- | --- | --- |
| Syntax and grammar | [Quick reference](../07_guide/quick_reference/syntax_quick_reference.md) · [Syntax guide](../07_guide/language/syntax.md) | [Simple grammar](01_unit/compiler/parser/grammar_simple_spec.md) |
| Types and inference | [Type system guide](../07_guide/language/type_system.md) | [Type system](01_unit/compiler/types/type_system_spec.md) · [Type inference](01_unit/compiler/types/type_inference_spec.md) |
| Nominal types and units | [Units guide](../07_guide/language/units.md) | [Unit registry](01_unit/compiler/types/units_newunit_registry_spec.md) |
| Module imports | [Module system](../07_guide/language/module_system.md) | [Import syntax](02_integration/compiler/import_syntax_spec.md) |

The [executable test tree](../../test/README.md) owns SSpec scenario source. The generated manuals in this directory mirror the test tree by level, including [unit](01_unit), [integration](02_integration), [system](03_system), [smoke](04_smoke), and [performance](05_perf). [Formal verification artifacts](00_formal_verification) describe the specific models and claims they check.

The [generated index](INDEX.md) lists the input specs from one `spipe-docgen` invocation. Run the corresponding `.spl` spec or Markdown doctest through the [test runner](../07_guide/infra/testing.md) for an execution verdict. Follow the [traceability guide](../07_guide/infra/traceability_enforcement.md) to audit requirement links and evidence.
