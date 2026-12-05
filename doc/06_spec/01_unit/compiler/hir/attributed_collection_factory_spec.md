# attributed_collection_factory_spec

> Executable spec of typed admission for attributed adaptive collection

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# attributed_collection_factory_spec

Executable spec of typed admission for attributed adaptive collection

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/hir/attributed_collection_factory_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of typed admission for attributed adaptive collection
factories, for the HIR maintainers who own
`src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl` and for
the owners of the `@collection_algorithm` attribute. The lowering wraps an
attributed initializer as `attributed_at_site(source, algorithm, site)`;
`validate_attributed_collection_factory` must then check, from typed HIR
evidence alone, that the source really produces the receiver's adaptive family
and the same generic arguments, before MIR erases that metadata.

## Operator workflow
Run: `simple test test/01_unit/compiler/hir/attributed_collection_factory_spec.spl`
from the repository root. Each scenario builds a fresh `HirLowering`, defines
the adaptive struct symbols and any factory function symbol by hand, calls the
validator, and reads `lowering.errors` and `lowering.diagnostic_messages`.

## Compatibility and limitations
Evidence is hand-built HIR, so the spec pins the validator contract, not
frontend type inference. A matching family does not prove generic key
capability, exact source and target identity, plan choice or MIR lowering;
those belong to later gates. The validator stays silent for unrelated method
names, unresolved return types, placeholder types, unresolved type parameters
and a user type that merely shares the name `AdaptiveTextSet` outside the
standard-library module.

## Verification guidance and troubleshooting
An extra diagnostic on an admitted case means the validator started to claim
proof it does not have. A missing diagnostic on a wrong family, a wrong generic
argument or a non-adaptive scalar return means typed evidence was dropped
before comparison. The expected message text names the offending family, for
example "factory returns AdaptiveTextMap, expected AdaptiveTextSet".

## Scenarios

### attributed collection factory admission

#### should reject a typed variable from another adaptive family

- Retain typed initializer evidence even when it is not a factory call
   - Expected: lowering.errors.len() equals `1)  # oracle: one mismatching factory yields exactly one HIR diagnostic`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-005
step("Retain typed initializer evidence even when it is not a factory call")
var lowering = HirLowering.new()
val set_id = lowering.symbols.define("AdaptiveTextSet", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false, Some(text_set_module))
val map_id = lowering.symbols.define("AdaptiveTextMap", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false, Some(text_map_module))
val source = HirExpr(kind: HirExprKind.Var(map_id), has_type_: true,
    type_: HirType(kind: HirTypeKind.Named(map_id, []), span: factory_span), span: factory_span)
val receiver = HirExpr(kind: HirExprKind.Var(set_id), type_: nil, span: factory_span)
lowering.validate_attributed_collection_factory(receiver, "attributed_at_site", [
    factory_arg(source), factory_arg(factory_literal("hash")),
    factory_arg(factory_literal("ast://typed-variable"))], factory_span)
expect(lowering.errors.len()).to_equal(1)  # oracle: one mismatching factory yields exactly one HIR diagnostic
expect(lowering.diagnostic_messages[0]).to_contain("factory returns AdaptiveTextMap, expected AdaptiveTextSet")
```

</details>

#### should reject resolved generic key mismatches in an attributed initializer

- Compare key and value arguments before MIR erases generic type metadata
   - Expected: lowering.errors.len() equals `1)  # oracle: one mismatching factory yields exactly one HIR diagnostic`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002 REQ-PSC-005
step("Compare key and value arguments before MIR erases generic type metadata")
var lowering = HirLowering.new()
val map_id = lowering.symbols.define("AdaptiveMap", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false,
    Some("lib.nogc_sync_mut.src.collections.adaptive_map"))
val integer = HirType(kind: HirTypeKind.Int(64, true), span: factory_span)
val string = HirType(kind: HirTypeKind.Str, span: factory_span)
val source = HirExpr(kind: HirExprKind.Var(map_id), has_type_: true,
    type_: HirType(kind: HirTypeKind.Named(map_id, [string, string]), span: factory_span), span: factory_span)
val receiver = HirExpr(kind: HirExprKind.Var(map_id), has_type_: true,
    type_: HirType(kind: HirTypeKind.Named(map_id, [integer, string]), span: factory_span), span: factory_span)
lowering.validate_attributed_collection_factory(receiver, "attributed_at_site", [
    factory_arg(source), factory_arg(factory_literal("ordered")),
    factory_arg(factory_literal("ast://typed-generic"))], factory_span)
expect(lowering.errors.len()).to_equal(1)  # oracle: one mismatching factory yields exactly one HIR diagnostic
expect(lowering.diagnostic_messages[0]).to_contain("generic arguments do not match AdaptiveMap")
```

</details>

#### should reject a resolved factory from another adaptive family

- Declare distinct adaptive set and map types and a typed map factory
   - Expected: lowering.errors.len() equals `1)  # oracle: one mismatching factory yields exactly one HIR diagnostic`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-005
step("Declare distinct adaptive set and map types and a typed map factory")
var lowering = HirLowering.new()
val set_id = lowering.symbols.define("AdaptiveTextSet", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false, Some(text_set_module))
val map_id = lowering.symbols.define("AdaptiveTextMap", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false, Some(text_map_module))
val map_type = HirType(kind: HirTypeKind.Named(map_id, []), span: factory_span)
val make_id = lowering.symbols.define("make_text_map", SymbolKind.Function,
    HirType(kind: HirTypeKind.Function([], map_type, []), span: factory_span),
    factory_span, Visibility.Private, false, nil)
val source = HirExpr(kind: HirExprKind.Call(
    HirExpr(kind: HirExprKind.Var(make_id), type_: nil, span: factory_span), [], []),
    type_: nil, span: factory_span)
val receiver = HirExpr(kind: HirExprKind.Var(set_id), type_: nil, span: factory_span)
lowering.validate_attributed_collection_factory(receiver, "attributed_at_site", [
    factory_arg(source), factory_arg(factory_literal("hash")),
    factory_arg(factory_literal("ast://same-source/first"))], factory_span)
expect(lowering.errors.len()).to_equal(1)  # oracle: one mismatching factory yields exactly one HIR diagnostic
expect(lowering.diagnostic_messages[0]).to_contain(
    "factory returns AdaptiveTextMap, expected AdaptiveTextSet")
```

</details>

#### should preserve matching generic arguments and ignore absent type metadata

- Admit equal concrete instantiations without reading a placeholder type
   - Expected: lowering.errors.len() equals `0)  # oracle: admitted or out-of-scope factories leave the diagnostic list empty`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002 REQ-PSC-005
step("Admit equal concrete instantiations without reading a placeholder type")
var lowering = HirLowering.new()
val map_id = lowering.symbols.define("AdaptiveMap", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false,
    Some("lib.nogc_sync_mut.src.collections.adaptive_map"))
val integer = HirType(kind: HirTypeKind.Int(64, true), span: factory_span)
val string = HirType(kind: HirTypeKind.Str, span: factory_span)
val map_type = HirType(kind: HirTypeKind.Named(map_id, [integer, string]), span: factory_span)
val receiver = HirExpr(kind: HirExprKind.Var(map_id), has_type_: true,
    type_: map_type, span: factory_span)
val matching = HirExpr(kind: HirExprKind.Var(map_id), has_type_: true,
    type_: map_type, span: factory_span)
val placeholder = HirExpr(kind: HirExprKind.Var(map_id), has_type_: false,
    type_: string, span: factory_span)
val unresolved_key = HirType(kind: HirTypeKind.TypeParam("K", []), span: factory_span)
val unresolved = HirExpr(kind: HirExprKind.Var(map_id), has_type_: true,
    type_: HirType(kind: HirTypeKind.Named(map_id, [unresolved_key, string]), span: factory_span), span: factory_span)
for source in [matching, placeholder, unresolved]:
    lowering.validate_attributed_collection_factory(receiver, "attributed_at_site", [
        factory_arg(source), factory_arg(factory_literal("auto")),
        factory_arg(factory_literal("ast://generic-preserved"))], factory_span)
expect(lowering.errors.len()).to_equal(0)  # oracle: admitted or out-of-scope factories leave the diagnostic list empty
```

</details>

#### should reject generic payload mismatches from a resolved factory signature

- Read generic return arguments from the resolved function symbol
   - Expected: lowering.errors.len() equals `1)  # oracle: one mismatching factory yields exactly one HIR diagnostic`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002 REQ-PSC-005
step("Read generic return arguments from the resolved function symbol")
var lowering = HirLowering.new()
val map_id = lowering.symbols.define("AdaptiveMap", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false,
    Some("lib.nogc_sync_mut.src.collections.adaptive_map"))
val integer = HirType(kind: HirTypeKind.Int(64, true), span: factory_span)
val string = HirType(kind: HirTypeKind.Str, span: factory_span)
val returned = HirType(kind: HirTypeKind.Named(map_id, [integer, integer]), span: factory_span)
val make_id = lowering.symbols.define("make_map", SymbolKind.Function,
    HirType(kind: HirTypeKind.Function([], returned, []), span: factory_span),
    factory_span, Visibility.Private, false, nil)
val source = HirExpr(kind: HirExprKind.Call(
    HirExpr(kind: HirExprKind.Var(make_id), type_: nil, span: factory_span), [], []),
    type_: nil, span: factory_span)
val receiver = HirExpr(kind: HirExprKind.Var(map_id), has_type_: true,
    type_: HirType(kind: HirTypeKind.Named(map_id, [integer, string]), span: factory_span), span: factory_span)
lowering.validate_attributed_collection_factory(receiver, "attributed_at_site", [
    factory_arg(source), factory_arg(factory_literal("hash")),
    factory_arg(factory_literal("ast://factory-generic"))], factory_span)
expect(lowering.errors.len()).to_equal(1)  # oracle: one mismatching factory yields exactly one HIR diagnostic
expect(lowering.diagnostic_messages[0]).to_contain("generic arguments do not match AdaptiveMap")
```

</details>

#### should admit a matching typed factory at two distinct sites

- Use the same typed factory at two stable parser site identities
   - Expected: lowering.errors.len() equals `0)  # oracle: admitted or out-of-scope factories leave the diagnostic list empty`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-003
step("Use the same typed factory at two stable parser site identities")
var lowering = HirLowering.new()
val set_id = lowering.symbols.define("AdaptiveTextSet", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false, Some(text_set_module))
val set_type = HirType(kind: HirTypeKind.Named(set_id, []), span: factory_span)
val make_id = lowering.symbols.define("make_text_set", SymbolKind.Function,
    HirType(kind: HirTypeKind.Function([], set_type, []), span: factory_span),
    factory_span, Visibility.Private, false, nil)
val source = HirExpr(kind: HirExprKind.Call(
    HirExpr(kind: HirExprKind.Var(make_id), type_: nil, span: factory_span), [], []),
    type_: nil, span: factory_span)
val receiver = HirExpr(kind: HirExprKind.Var(set_id), type_: nil, span: factory_span)
lowering.validate_attributed_collection_factory(receiver, "attributed_at_site", [
    factory_arg(source), factory_arg(factory_literal("linear")),
    factory_arg(factory_literal("ast://same-source/first"))], factory_span)
lowering.validate_attributed_collection_factory(receiver, "attributed_at_site", [
    factory_arg(source), factory_arg(factory_literal("ordered")),
    factory_arg(factory_literal("ast://same-source/second"))], factory_span)
expect(lowering.errors.len()).to_equal(0)  # oracle: admitted or out-of-scope factories leave the diagnostic list empty
```

</details>

#### should reject a resolved factory returning a non-adaptive type

- Use a typed scalar factory as the source of an attributed adaptive set
   - Expected: lowering.errors.len() equals `1)  # oracle: one mismatching factory yields exactly one HIR diagnostic`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-005
step("Use a typed scalar factory as the source of an attributed adaptive set")
var lowering = HirLowering.new()
val set_id = lowering.symbols.define("AdaptiveTextSet", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false, Some(text_set_module))
val make_id = lowering.symbols.define("make_text", SymbolKind.Function,
    HirType(kind: HirTypeKind.Function([], HirType(kind: HirTypeKind.Str,
        span: factory_span), []), span: factory_span),
    factory_span, Visibility.Private, false, nil)
val source = HirExpr(kind: HirExprKind.Call(
    HirExpr(kind: HirExprKind.Var(make_id), type_: nil, span: factory_span), [], []),
    type_: nil, span: factory_span)
val receiver = HirExpr(kind: HirExprKind.Var(set_id), type_: nil, span: factory_span)
lowering.validate_attributed_collection_factory(receiver, "attributed_at_site", [
    factory_arg(source), factory_arg(factory_literal("hash")),
    factory_arg(factory_literal("ast://wrong-scalar"))], factory_span)
expect(lowering.errors.len()).to_equal(1)  # oracle: one mismatching factory yields exactly one HIR diagnostic
expect(lowering.diagnostic_messages[0]).to_contain(
    "factory returns text, expected AdaptiveTextSet")
```

</details>

#### should leave unrelated methods and unresolved factory types unchanged

- Keep unrelated method dispatch and unknown return evidence on the existing path
   - Expected: lowering.errors.len() equals `0)  # oracle: admitted or out-of-scope factories leave the diagnostic list empty`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Keep unrelated method dispatch and unknown return evidence on the existing path")
var lowering = HirLowering.new()
val set_id = lowering.symbols.define("AdaptiveTextSet", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false, Some(text_set_module))
val receiver = HirExpr(kind: HirExprKind.Var(set_id), type_: nil, span: factory_span)
val unresolved = HirExpr(kind: HirExprKind.MethodCall(receiver, "new", [],
    MethodResolution.Unresolved), type_: nil, span: factory_span)
val args = [factory_arg(unresolved), factory_arg(factory_literal("hash")),
    factory_arg(factory_literal("ast://unknown"))]
lowering.validate_attributed_collection_factory(receiver, "attributed_at_site", args, factory_span)
lowering.validate_attributed_collection_factory(receiver, "other_method", args, factory_span)
expect(lowering.errors.len()).to_equal(0)  # oracle: admitted or out-of-scope factories leave the diagnostic list empty
```

</details>

#### should leave a user-defined same-name type outside stdlib admission

- Use an unrelated type named AdaptiveTextSet in another module
   - Expected: lowering.errors.len() equals `0)  # oracle: admitted or out-of-scope factories leave the diagnostic list empty`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-005
step("Use an unrelated type named AdaptiveTextSet in another module")
var lowering = HirLowering.new()
val local_id = lowering.symbols.define("AdaptiveTextSet", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false, Some("app.custom_collections"))
val map_id = lowering.symbols.define("AdaptiveTextMap", SymbolKind.Struct, nil,
    factory_span, Visibility.Private, false, Some(text_map_module))
val map_type = HirType(kind: HirTypeKind.Named(map_id, []), span: factory_span)
val make_id = lowering.symbols.define("make_text_map", SymbolKind.Function,
    HirType(kind: HirTypeKind.Function([], map_type, []), span: factory_span),
    factory_span, Visibility.Private, false, nil)
val source = HirExpr(kind: HirExprKind.Call(
    HirExpr(kind: HirExprKind.Var(make_id), type_: nil, span: factory_span), [], []),
    type_: nil, span: factory_span)
val receiver = HirExpr(kind: HirExprKind.Var(local_id), type_: nil, span: factory_span)
lowering.validate_attributed_collection_factory(receiver, "attributed_at_site", [
    factory_arg(source), factory_arg(factory_literal("hash")),
    factory_arg(factory_literal("ast://custom-type"))], factory_span)
expect(lowering.errors.len()).to_equal(0)  # oracle: admitted or out-of-scope factories leave the diagnostic list empty
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-001`
- `REQ-PSC-005`
- `REQ-PSC-002`
- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `9c9fa508dade9bf152dffd1a5a19fde2e715cd5ad42ee24fff683589eeef33de`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `9c9fa508dade9bf152dffd1a5a19fde2e715cd5ad42ee24fff683589eeef33de`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `9c9fa508dade9bf152dffd1a5a19fde2e715cd5ad42ee24fff683589eeef33de`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/hir/attributed_collection_factory_spec.spl
mirror: doc/06_spec/01_unit/compiler/hir/attributed_collection_factory_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/hir/attributed_collection_factory_spec.spl:61:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'should reject a typed variable from another adaptive family' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/hir/attributed_collection_factory_spec.spl:78:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'should reject resolved generic key mismatches in an attributed initializer' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/hir/attributed_collection_factory_spec.spl:97:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'should reject a resolved factory from another adaptive family' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/hir/attributed_collection_factory_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
