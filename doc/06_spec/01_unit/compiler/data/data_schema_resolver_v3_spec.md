# data_schema_resolver_v3_spec

> Contract for the V3 data schema resolver, which consumes complete semantic-owner

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 11 | 11 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# data_schema_resolver_v3_spec

Contract for the V3 data schema resolver, which consumes complete semantic-owner

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/data_schema_resolver_v3_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Contract for the V3 data schema resolver, which consumes complete semantic-owner
type identities (nested nominal and reference types with their qualifiers)
instead of flat spelling. A nested identity must survive resolution intact with
its schema-local attribute id and V3 contract version. Changing reference
mutability, the nominal declaration or the declaring module prevents an
attribute merge, forged identity versions or byte lengths are refused, and
forwarding keeps the exact rich type and the shared property dependency rules.
The V3 digest includes full type qualifiers and explicit fieldless views, while
equivalent bound identities, reversed declaration order and repeated matching
origins keep it. The dedicated SDN V3 decoder keeps a full type expression as
explicitly unbound syntax with its source location. Readers are the compiler
authors who own `src/compiler/00.common/data/` and the language-binding lane that
turns syntax into validated identities.
## Operator workflow
Run `bin/simple test test/01_unit/compiler/data/data_schema_resolver_v3_spec.spl`.
Scenarios build declarations with the `rich_*` helpers, resolve them through
`data_schema_resolve_v3` and read the surface, digests and diagnostics back.
## Compatibility and limitations
These are transport fixtures: they do not establish language name or alias
binding, which the HIR adapter lane covers. Parsing and import parity and
generated field behavior are out of scope; the frontend type-binding lane must
turn SDN syntax into a validated semantic identity before it can enter this
resolver. The V1 and V2 wrappers are pinned by the compatibility spec.
## Verification guidance and troubleshooting
A failure in an identity scenario means a nominal, qualifier or module
difference was merged or a forged identity was accepted. A failing digest
scenario means a qualifier or an empty view no longer changes the V3 digest, or
declaration order started to change it. A failing SDN scenario means a legacy
`args` key or an old schema version was accepted.

## Scenarios

### Rich semantic type data schema resolver V3

#### retains the complete nested structural identity and its version

- Resolve a nested mutable-reference identity with an explicit view and a stored property contract
   - Expected: surface.contract_version equals `3)  # oracle: contract_version 3 is the V3 rich-type schema contract`
   - Expected: surface.tree equals `compiler.ast`
   - Expected: data_semantic_type_identity_equal_v1(surface.attrs[0].type_identity, key) is true
   - Expected: surface.attrs[0].id.ordinal equals `1)  # oracle: a single attribute receives the first canonical ordinal`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
step("Resolve a nested mutable-reference identity with an explicit view and a stored property contract")
val key = rich_nested("mutable")
val surface = rich_resolve([rich_decl("value", key, rich_at())]).unwrap()
expect(surface.contract_version).to_equal(3)  # oracle: contract_version 3 is the V3 rich-type schema contract
expect(surface.tree).to_equal("compiler.ast")
expect(data_semantic_type_identity_equal_v1(surface.attrs[0].type_identity, key)).to_equal(true)
expect(surface.attrs[0].id.ordinal).to_equal(1)  # oracle: a single attribute receives the first canonical ordinal
```

</details>

#### rejects a nested reference qualifier disagreement with both origins

- Declare the same attribute twice, once with a mutable and once with an immutable nested reference qualifier
   - Expected: diagnostics[0].kind == DataSchemaErrorKindV1.TypeConflict is true
   - Expected: diagnostics[0].first.line equals `2)  # oracle: the mutable declaration was created at line 2`
   - Expected: diagnostics[0].second.line equals `3)  # oracle: the immutable declaration was created at line 3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare the same attribute twice, once with a mutable and once with an immutable nested reference qualifier")
val mutable = rich_decl("value", rich_nested("mutable"), rich_at(2))
val immutable = rich_decl("value", rich_nested("immutable"), rich_at(3))
val diagnostics = rich_resolve([mutable, immutable]).unwrap_err()
expect(diagnostics[0].kind == DataSchemaErrorKindV1.TypeConflict).to_equal(true)
expect(diagnostics[0].first.line).to_equal(2)  # oracle: the mutable declaration was created at line 2
expect(diagnostics[0].second.line).to_equal(3)  # oracle: the immutable declaration was created at line 3
```

</details>

#### keeps nominal types and declaring modules distinct despite common representation

- Declare RegionId and ObjId over one representation, then RegionId again from a different declaring module
   - Expected: rich_resolve([region, object]).is_err() is true
   - Expected: rich_resolve([region, other_module]).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare RegionId and ObjId over one representation, then RegionId again from a different declaring module")
val region = rich_decl("value", rich_nominal("RegionId"), rich_at())
val object = rich_decl("value", rich_nominal("ObjId"), rich_at(2))
expect(rich_resolve([region, object]).is_err()).to_equal(true)
val other_module = rich_decl("value", rich_nominal("RegionId", "other.ids"), rich_at(3))
expect(rich_resolve([region, other_module]).is_err()).to_equal(true)
```

</details>

#### merges matching already-bound identities without consulting source spelling

- Merge an SPL declaration with an SDN declaration that carries the same bound identity
   - Expected: surface.attrs[0].provenances.len() equals `2)  # oracle: one SPL origin and one SDN origin are kept`
   - Expected: surface.schema_digest equals `rich_resolve([first]).unwrap().schema_digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Merge an SPL declaration with an SDN declaration that carries the same bound identity")
val key = rich_nested("immutable")
val first = rich_decl("value", key, rich_at())
var second = rich_decl("value", key, rich_at(9))
second.provenance = data_decl_provenance_v1(DataDeclOriginV1.Sdn, "rich.sdn", 9, "compiler.ast")
val surface = rich_resolve([first, second]).unwrap()
expect(surface.attrs[0].provenances.len()).to_equal(2)  # oracle: one SPL origin and one SDN origin are kept
expect(surface.schema_digest).to_equal(rich_resolve([first]).unwrap().schema_digest)
```

</details>

#### rejects forged identity length and unsupported identity versions

- Resolve a declaration with a forged identity length, then one with an unsupported identity version
   - Expected: rich_resolve([rich_decl("value", bad_length, rich_at())]).is_err() is true
   - Expected: rich_resolve([rich_decl("value", bad_version, rich_at())]).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve a declaration with a forged identity length, then one with an unsupported identity version")
val valid = rich_nominal("RegionId")
val bad_length = DataSemanticTypeIdentityV1(version: valid.version, canonical: valid.canonical, byte_len: 1)
expect(rich_resolve([rich_decl("value", bad_length, rich_at())]).is_err()).to_equal(true)
val bad_version = DataSemanticTypeIdentityV1(version: 99, canonical: valid.canonical, byte_len: valid.byte_len)
expect(rich_resolve([rich_decl("value", bad_version, rich_at())]).is_err()).to_equal(true)
```

</details>

#### binds forwarding to exact rich type equality and shared property rules

- Forward an alias to a target with a different qualifier, then with the exact same identity
   - Expected: surface.properties[0].property.dependencies equals `["target"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Forward an alias to a target with a different qualifier, then with the exact same identity")
val target = rich_decl("target", rich_nested("immutable"), rich_at())
var alias = rich_decl("alias", rich_nested("mutable"), rich_at(2))
alias.property.kind = DataPropertyKindV2.Forwarded
alias.property.forward_attr = "target"
expect(rich_resolve([target, alias]).unwrap_err()[0].message).to_contain("different exact type")
alias.type_identity = target.type_identity
val surface = rich_resolve([target, alias]).unwrap()
expect(surface.properties[0].property.dependencies).to_equal(["target"])
```

</details>

#### includes full type qualifiers and explicit empty views in the V3 digest

- Resolve the mutable and immutable variants, then add an explicit empty view, and compare the digests
   - Expected: mutable.schema_digest == immutable.schema_digest is false
   - Expected: fieldless.schema_digest == mutable.schema_digest is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve the mutable and immutable variants, then add an explicit empty view, and compare the digests")
val mutable = rich_resolve([rich_decl("value", rich_nested("mutable"), rich_at())]).unwrap()
val immutable = rich_resolve([rich_decl("value", rich_nested("immutable"), rich_at())]).unwrap()
expect(mutable.schema_digest == immutable.schema_digest).to_equal(false)
val views = rich_views() + [DataViewDeclV2(tree: "compiler.ast", name: "compiler.ast.Empty", provenance: rich_at())]
val fieldless = data_schema_resolve_v3(data_schema_authority_v1("compiler.ast", ["compiler.ast"]), views,
    [rich_decl("value", rich_nested("mutable"), rich_at())]).unwrap()
expect(fieldless.schema_digest == mutable.schema_digest).to_equal(false)
```

</details>

#### preserves declaration order independence and canonical ordinal assignment

- Resolve the same two declarations in forward and in reverse order
   - Expected: forward.schema_digest equals `reverse.schema_digest`
   - Expected: reverse.attrs[0].name equals `a`
   - Expected: reverse.attrs[1].name equals `b`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve the same two declarations in forward and in reverse order")
val a = rich_decl("a", rich_nominal("RegionId"), rich_at())
val b = rich_decl("b", rich_nested("mutable"), rich_at(2))
val forward = rich_resolve([a, b]).unwrap()
val reverse = rich_resolve([b, a]).unwrap()
expect(forward.schema_digest).to_equal(reverse.schema_digest)
expect(reverse.attrs[0].name).to_equal("a")
expect(reverse.attrs[1].name).to_equal("b")
```

</details>

#### keeps full SDN type expressions explicitly unbound until the language owner binds

- Read a full SDN type expression through the V3 reader without binding it to a type
   - Expected: input.decls[0].type_source equals `Result<compiler.Box<[i64]>, text>`
   - Expected: input.decls[0].provenance.path equals `rich.sdn`
   - Expected: input.views[0].name equals `compiler.ast.Binary`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read a full SDN type expression through the V3 reader without binding it to a type")
val input = data_schema_unbound_from_sdn_v3(rich_sdn(), "rich.sdn", "compiler.ast").unwrap()
expect(input.decls[0].type_source).to_equal("Result<compiler.Box<[i64]>, text>")
expect(input.decls[0].provenance.path).to_equal("rich.sdn")
expect(input.decls[0].provenance.line).to_be_greater_than(0)
expect(input.views[0].name).to_equal("compiler.ast.Binary")
```

</details>

#### rejects legacy args and unknown keys in V3 input rather than inventing a nominal key

- Add a legacy args key to the V3 SDN input, then change its schema version to v2
   - Expected: data_schema_unbound_from_sdn_v3(with_args, "rich.sdn", "compiler.ast").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Add a legacy args key to the V3 SDN input, then change its schema version to v2")
val with_args = rich_sdn().replace("                    required: true", "                    args: [text]\n                    required: true")
expect(data_schema_unbound_from_sdn_v3(with_args, "rich.sdn", "compiler.ast").is_err()).to_equal(true)
expect(data_schema_unbound_from_sdn_v3(rich_sdn().replace("simple.data-policy/v3", "simple.data-policy/v2"),
    "rich.sdn", "compiler.ast").is_err()).to_equal(true)
```

</details>

#### retains shared authority, applicability and dependency refusal

- Resolve a declaration from an unauthorized owner, then one that depends on a missing attribute
   - Expected: rich_resolve([unauthorized]).unwrap_err()[0].kind == DataSchemaErrorKindV1.UnauthorizedInjection is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve a declaration from an unauthorized owner, then one that depends on a missing attribute")
var unauthorized = rich_decl("value", rich_nominal("RegionId"), rich_at())
unauthorized.provenance = data_decl_provenance_v1(DataDeclOriginV1.Sdn, "foreign.sdn", 1, "foreign.owner")
expect(rich_resolve([unauthorized]).unwrap_err()[0].kind == DataSchemaErrorKindV1.UnauthorizedInjection).to_equal(true)
var missing_dependency = rich_decl("value", rich_nominal("RegionId"), rich_at())
missing_dependency.property.dependencies = ["missing"]
expect(rich_resolve([missing_dependency]).unwrap_err()[0].message).to_contain("missing dependency")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 11 |
| Active scenarios | 11 |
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

- Canonical SPipe generation for source `590496b7bfd1fbc33e2afa1349e94eed3176986abcb706fec08886492f1490ea`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `590496b7bfd1fbc33e2afa1349e94eed3176986abcb706fec08886492f1490ea`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `590496b7bfd1fbc33e2afa1349e94eed3176986abcb706fec08886492f1490ea`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/data/data_schema_resolver_v3_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/data_schema_resolver_v3_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/data_schema_resolver_v3_spec.spl:86:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains the complete nested structural identity and its version' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/data_schema_resolver_v3_spec.spl:96:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rejects a nested reference qualifier disagreement with both origins' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/data_schema_resolver_v3_spec.spl:105:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps nominal types and declaring modules distinct despite common representation' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/data/data_schema_resolver_v3_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
