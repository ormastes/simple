# data_schema_resolver_compatibility_spec

> Compatibility contract for the versioned data schema wrappers. The V1 and V2

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# data_schema_resolver_compatibility_spec

Compatibility contract for the versioned data schema wrappers. The V1 and V2

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/data_schema_resolver_compatibility_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Compatibility contract for the versioned data schema wrappers. The V1 and V2
resolvers now run on one shared normalized reducer, and this spec pins that the
public wrappers keep their prior logical outputs and diagnostics: a known V1
serialization digest, canonical attribute and alias results, declaration
provenance order and schema-local ordinal assignment. Invalid declaration and
owner diagnostics keep their input order before reduction, a type conflict keeps
its exact established message and takes precedence over a requiredness conflict
for the same duplicate declaration, and V2 keeps its explicit fieldless views,
properties, contract version and frozen V1 projection. Readers are the compiler
authors who own `src/compiler/00.common/data/` and anyone refactoring the
reducer, the property extraction or the SDN reader.
## Operator workflow
Run `bin/simple test test/01_unit/compiler/data/data_schema_resolver_compatibility_spec.spl`.
The original V1 and V2 resolver specs in the same directory must be run with it
whenever an admitted runtime is available. Each scenario builds declarations
with the `compat_*` helpers and resolves them through `data_schema_resolve_v1`
or `data_schema_resolve_v2`.
## Compatibility and limitations
These are runtime assertions only; authored source alone does not establish a
compatibility pass. Static equality of the digest body is useful source evidence
but does not replace executing these scenarios and the original specs. The V3
reducer has its own spec.
## Verification guidance and troubleshooting
A failing digest scenario means the V1 serialization changed: check whether the
change is intended before touching the pinned SHA-256. A failing ordering or
message scenario means a wrapper no longer reports diagnostics in input order, or
the type-conflict wording or precedence moved.

## Scenarios

### Versioned data schema compatibility

#### retains the frozen V1 serialization digest for an independent known fixture

- Verify canonical identities
- Resolve one span attribute of type compiler.SourceSpan and compare its digest with the frozen V1 serialization
   - Expected: surface.schema_digest equals `6c9d0a1a1cbce71f4df27655cde5de03fb7f925c1e2e57cfc7a739f86cd21406`
   - Expected: surface.attrs[0].id.ordinal equals `1)  # oracle: span is the only attribute, so the first canonical ordinal is 1`
   - Expected: surface.attrs[0].type_canonical equals `compiler.SourceSpan`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
step("Verify canonical identities")
step("Resolve one span attribute of type compiler.SourceSpan and compare its digest with the frozen V1 serialization")
val surface = compat_resolve([compat_attr("span", "compiler.SourceSpan", compat_at())]).unwrap()
# SHA-256 of the literal frozen V1 serialization, independent of reducer
# implementation: tree=12:compiler.ast; span/SourceSpan/Required/Binary.
expect(surface.schema_digest).to_equal("6c9d0a1a1cbce71f4df27655cde5de03fb7f925c1e2e57cfc7a739f86cd21406")
expect(surface.attrs[0].id.ordinal).to_equal(1)  # oracle: span is the only attribute, so the first canonical ordinal is 1
expect(surface.attrs[0].type_canonical).to_equal("compiler.SourceSpan")
```

</details>

#### retains canonical order, alias conversion and declaration provenance order

- Declare z through an alias and again by its canonical type, plus a, and resolve them with the alias mapped to compiler.SourceSpan
   - Expected: surface.attrs[0].name equals `a`
   - Expected: surface.attrs[1].name equals `z`
   - Expected: surface.attrs[1].provenances[0].line equals `7)  # oracle: the aliased z declaration was created at line 7`
   - Expected: surface.attrs[1].provenances[1].line equals `9)  # oracle: the second z declaration was created at line 9`
   - Expected: surface.attrs[1].type_canonical equals `compiler.SourceSpan`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare z through an alias and again by its canonical type, plus a, and resolve them with the alias mapped to compiler.SourceSpan")
val first = compat_attr("z", "Alias", compat_at(7))
val second = compat_attr("a", "compiler.SourceSpan", compat_at(8))
val third = compat_attr("z", "compiler.SourceSpan", compat_at(9))
val surface = data_schema_resolve_v1(data_schema_authority_v1("compiler.ast", ["compiler.ast"]),
    [first, second, third], [data_type_alias_v1("Alias", "compiler.SourceSpan")]).unwrap()
expect(surface.attrs[0].name).to_equal("a")
expect(surface.attrs[1].name).to_equal("z")
expect(surface.attrs[1].provenances[0].line).to_equal(7)  # oracle: the aliased z declaration was created at line 7
expect(surface.attrs[1].provenances[1].line).to_equal(9)  # oracle: the second z declaration was created at line 9
expect(surface.attrs[1].type_canonical).to_equal("compiler.SourceSpan")
```

</details>

#### retains validation diagnostic ordering before reduction

- Resolve one malformed declaration together with one from an unauthorized owner
   - Expected: diagnostics.len() equals `2)  # oracle: both bad declarations are reported, none is dropped`
   - Expected: diagnostics[0].kind == DataSchemaErrorKindV1.InvalidDeclaration is true
   - Expected: diagnostics[0].first.line equals `2)  # oracle: the malformed declaration was created at line 2`
   - Expected: diagnostics[1].kind == DataSchemaErrorKindV1.UnauthorizedInjection is true
   - Expected: diagnostics[1].first.line equals `3)  # oracle: the unauthorized declaration was created at line 3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve one malformed declaration together with one from an unauthorized owner")
var malformed = compat_attr("bad", "", compat_at(2))
val unauthorized = compat_attr("foreign", "compiler.SourceSpan", compat_at(3, "foreign.owner"))
val diagnostics = compat_resolve([malformed, unauthorized]).unwrap_err()
expect(diagnostics.len()).to_equal(2)  # oracle: both bad declarations are reported, none is dropped
expect(diagnostics[0].kind == DataSchemaErrorKindV1.InvalidDeclaration).to_equal(true)
expect(diagnostics[0].first.line).to_equal(2)  # oracle: the malformed declaration was created at line 2
expect(diagnostics[1].kind == DataSchemaErrorKindV1.UnauthorizedInjection).to_equal(true)
expect(diagnostics[1].first.line).to_equal(3)  # oracle: the unauthorized declaration was created at line 3
```

</details>

#### retains exact conflict text and type-before-requiredness precedence

- Resolve two declarations of span that differ in both type and requiredness
   - Expected: diagnostics.len() equals `1)  # oracle: only the type conflict is reported because it takes precedence ... (full value in folded executable source)`
   - Expected: diagnostics[0].kind == DataSchemaErrorKindV1.TypeConflict is true
   - Expected: diagnostics[0].message equals `attribute type 'span': 'compiler.SourceSpan' at spl:compat.spl:1 conflicts wi... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve two declarations of span that differ in both type and requiredness")
val first = compat_attr("span", "compiler.SourceSpan", compat_at(1))
var second = compat_attr("span", "compiler.RegionId", compat_at(4))
second.requiredness = DataRequirednessV1.Optional
val diagnostics = compat_resolve([first, second]).unwrap_err()
expect(diagnostics.len()).to_equal(1)  # oracle: only the type conflict is reported because it takes precedence over requiredness
expect(diagnostics[0].kind == DataSchemaErrorKindV1.TypeConflict).to_equal(true)
expect(diagnostics[0].message).to_equal("attribute type 'span': 'compiler.SourceSpan' at spl:compat.spl:1 conflicts with 'compiler.RegionId' at spl:compat.spl:4")
```

</details>

#### retains V2 explicit views, properties and V1 projection digest

- Resolve the same declaration through the V1 resolver and the V2 resolver with two explicit views
   - Expected: v2.contract_version equals `2)  # oracle: contract_version 2 is the V2 schema contract`
   - Expected: v2.views[0].name equals `compiler.ast.Binary`
   - Expected: v2.views[1].name equals `compiler.ast.Empty`
   - Expected: v2.base.schema_digest equals `compat_resolve([base]).unwrap().schema_digest`
   - Expected: v2.properties[0].property.phase equals `core`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Resolve the same declaration through the V1 resolver and the V2 resolver with two explicit views")
val base = compat_attr("span", "compiler.SourceSpan", compat_at())
val property = DataPropertyContractV2(kind: DataPropertyKindV2.Stored,
    visibility: DataVisibilityV2.Public, visibility_owner: "", writable: false,
    mutation_owner: "", getter: "", setter: "", forward_attr: "", phase: "core",
    read_effects: [], write_effects: [], dependencies: [])
val views = [DataViewDeclV2(tree: "compiler.ast", name: "compiler.ast.Empty", provenance: compat_at()),
    DataViewDeclV2(tree: "compiler.ast", name: "compiler.ast.Binary", provenance: compat_at())]
val v2 = data_schema_resolve_v2(data_schema_authority_v1("compiler.ast", ["compiler.ast"]),
    views, [DataAttrDeclV2(base: base, property: property)], []).unwrap()
expect(v2.contract_version).to_equal(2)  # oracle: contract_version 2 is the V2 schema contract
expect(v2.views[0].name).to_equal("compiler.ast.Binary")
expect(v2.views[1].name).to_equal("compiler.ast.Empty")
expect(v2.base.schema_digest).to_equal(compat_resolve([base]).unwrap().schema_digest)
expect(v2.properties[0].property.phase).to_equal("core")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-001`
- `REQ-013`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `aad7822f3add116dd4ac3750823a37fc623166da491003e7b3016462f3915efa`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `aad7822f3add116dd4ac3750823a37fc623166da491003e7b3016462f3915efa`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `aad7822f3add116dd4ac3750823a37fc623166da491003e7b3016462f3915efa`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/data/data_schema_resolver_compatibility_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/data_schema_resolver_compatibility_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/data_schema_resolver_compatibility_spec.spl:55:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains the frozen V1 serialization digest for an independent known fixture' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/data_schema_resolver_compatibility_spec.spl:66:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains canonical order, alias conversion and declaration provenance order' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/data_schema_resolver_compatibility_spec.spl:79:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains validation diagnostic ordering before reduction' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/data/data_schema_resolver_compatibility_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
