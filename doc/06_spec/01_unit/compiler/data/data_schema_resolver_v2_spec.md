# data_schema_resolver_v2_spec

> Contract for the shared SPL and SDN data schema resolver V2: explicit views and

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 25 | 25 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# data_schema_resolver_v2_spec

Contract for the shared SPL and SDN data schema resolver V2: explicit views and

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/data_schema_resolver_v2_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Contract for the shared SPL and SDN data schema resolver V2: explicit views and
logical property contracts over the frozen V1 name and type resolver. Views are
declared independently of fields, including fieldless views. Each property is
stored, computed or forwarded, with explicit access owners, phase, effects and
dependencies, resolved under the tree's explicit authority. An SPL declaration
and the equivalent dedicated V2 SDN input enter the same resolver, so their
outer digests and exact canonical types agree, each origin stays available, and
matching dual declarations keep both provenances without changing the semantic
identity. The V1 projection stays unchanged for legacy consumers, and the V2
digest also covers views, access owners, kinds, accessor symbols, phase, effects
and dependencies. Readers are the compiler authors who own
`src/compiler/00.common/data/`.
## Operator workflow
Run `bin/simple test test/01_unit/compiler/data/data_schema_resolver_v2_spec.spl`
with an admitted self-hosted runtime. Scenarios build declarations with the `v2_*`
helpers, resolve them through `data_schema_resolve_v2` or the SDN reader and read
back the surface, digests and diagnostics.
## Compatibility and limitations
These are structural assertions. They are not evidence of source annotation
parsing, body or type binding, generated field access, effect purity, lifecycle
enforcement, storage conversion or runtime observation, and carry no Rust-seed
qualification. The V1 and V3 resolvers have their own specs.
## Verification guidance and troubleshooting
A failing view or authority scenario means an undeclared view or foreign owner was
accepted. A failing property scenario means a malformed stored, computed or
forwarded contract, a missing dependency or a dependency cycle was resolved. A
failing digest scenario means declaration order, duplicates or a restriction
owner changed the semantic identity. A failing SDN scenario means an unknown key,
a duplicate key, a wrong scalar, list or mapping shape or an old schema version
was accepted.

## Scenarios

### Shared SPL and SDN data schema resolver V2

#### retains explicitly declared fieldless views in the semantic identity

- Resolve an empty view list and a single explicit fieldless view, then compare the digests
   - Expected: fieldless.contract_version equals `2)  # oracle: contract_version 2 is the V2 schema contract`
   - Expected: fieldless.views[0].name equals `compiler.ast.Empty`
   - Expected: fieldless.base.attrs.len() equals `0)  # oracle: a fieldless view declares no attributes`
   - Expected: fieldless.schema_digest == empty.schema_digest is false
   - Expected: fieldless.base.schema_digest equals `empty.base.schema_digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-001
step("Resolve an empty view list and a single explicit fieldless view, then compare the digests")
val empty = v2_resolve_views([], v2_views([])).unwrap()
val fieldless = v2_resolve_views([], v2_views(["compiler.ast.Empty"])).unwrap()
expect(fieldless.contract_version).to_equal(2)  # oracle: contract_version 2 is the V2 schema contract
expect(fieldless.views[0].name).to_equal("compiler.ast.Empty")
expect(fieldless.base.attrs.len()).to_equal(0)  # oracle: a fieldless view declares no attributes
expect(fieldless.schema_digest == empty.schema_digest).to_equal(false)
expect(fieldless.base.schema_digest).to_equal(empty.base.schema_digest)
```

</details>

#### resolves equivalent SPL and SDN input through one base authority

- Resolve the same source_span attribute from SPL and from the dedicated V2 SDN input and compare digests
   - Expected: sdn.schema_digest equals `spl.schema_digest`
   - Expected: sdn.base.attrs[0].type_canonical equals `compiler.SourceSpan`
   - Expected: sdn.base.attrs[0].provenances[0].path equals `schema.sdn`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve the same source_span attribute from SPL and from the dedicated V2 SDN input and compare digests")
val spl = v2_resolve([v2_attr("source_span", v2_stored())]).unwrap()
val sdn = v2_sdn_resolve(v2_sdn_fixture()).unwrap()
expect(sdn.schema_digest).to_equal(spl.schema_digest)
expect(sdn.base.attrs[0].type_canonical).to_equal("compiler.SourceSpan")
expect(sdn.base.attrs[0].provenances[0].path).to_equal("schema.sdn")
expect(sdn.base.attrs[0].provenances[0].line).to_be_greater_than(0)
```

</details>

#### unions matching dual declarations and retains both provenances

- Resolve an SPL declaration together with the same declaration read from SDN
   - Expected: both.base.attrs[0].provenances.len() equals `2)  # oracle: one SPL and one SDN declaration of source_span`
   - Expected: both.views[0].provenances.len() equals `2)  # oracle: the Binary view is declared by both inputs`
   - Expected: both.schema_digest equals `v2_resolve([decls[0]]).unwrap().schema_digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve an SPL declaration together with the same declaration read from SDN")
val from_sdn = data_schema_decls_from_sdn_v2(v2_sdn_fixture(), "schema.sdn", "compiler.ast").unwrap()
val decls = [v2_attr("source_span", v2_stored())] + from_sdn.decls
val both = v2_resolve_views(decls, v2_views(["compiler.ast.Binary"]) + from_sdn.views).unwrap()
expect(both.base.attrs[0].provenances.len()).to_equal(2)  # oracle: one SPL and one SDN declaration of source_span
expect(both.views[0].provenances.len()).to_equal(2)  # oracle: the Binary view is declared by both inputs
expect(both.schema_digest).to_equal(v2_resolve([decls[0]]).unwrap().schema_digest)
```

</details>

#### keeps the V1 projection digest and contract unchanged

- Resolve one declaration through the V1 resolver and through the V2 resolver
   - Expected: v2.base.contract_version equals `1)  # oracle: the V2 base keeps the frozen V1 contract version 1`
   - Expected: v2.base.schema_digest equals `v1.schema_digest`
   - Expected: v2.schema_digest == v1.schema_digest is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Resolve one declaration through the V1 resolver and through the V2 resolver")
val decl = v2_attr("source_span", v2_stored())
val v1 = data_schema_resolve_v1(data_schema_authority_v1("compiler.ast", ["compiler.ast"]), [decl.base], []).unwrap()
val v2 = v2_resolve([decl]).unwrap()
expect(v2.base.contract_version).to_equal(1)  # oracle: the V2 base keeps the frozen V1 contract version 1
expect(v2.base.schema_digest).to_equal(v1.schema_digest)
expect(v2.schema_digest == v1.schema_digest).to_equal(false)
```

</details>

#### rejects undeclared views and unauthorized explicit view injection

- Resolve a declaration whose view is not declared, then an explicit view injected by a foreign owner
   - Expected: v2_resolve_views([v2_attr("span", v2_stored())], []).is_err() is true
   - Expected: diagnostics[0].kind == DataSchemaErrorKindV1.UnauthorizedInjection is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve a declaration whose view is not declared, then an explicit view injected by a foreign owner")
expect(v2_resolve_views([v2_attr("span", v2_stored())], []).is_err()).to_equal(true)
val forged = DataViewDeclV2(tree: "compiler.ast", name: "compiler.ast.Binary",
    provenance: data_decl_provenance_v1(DataDeclOriginV1.Sdn, "foreign.sdn", 1, "foreign.owner"))
val diagnostics = v2_resolve_views([], [forged]).unwrap_err()
expect(diagnostics[0].kind == DataSchemaErrorKindV1.UnauthorizedInjection).to_equal(true)
```

</details>

#### rejects a nominal type conflict rather than replacing one declaration

- Declare span as SourceSpan from SPL and as RegionId from SDN
   - Expected: diagnostics[0].kind == DataSchemaErrorKindV1.TypeConflict is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare span as SourceSpan from SPL and as RegionId from SDN")
val left = v2_attr("span", v2_stored())
var right = v2_attr("span", v2_stored(), "compiler.ast.Binary", "compiler.RegionId")
right.base.provenance = data_decl_provenance_v1(DataDeclOriginV1.Sdn, "other.sdn", 7, "compiler.ast")
val diagnostics = v2_resolve([left, right]).unwrap_err()
expect(diagnostics[0].kind == DataSchemaErrorKindV1.TypeConflict).to_equal(true)
expect(diagnostics[0].message).to_contain("other.sdn:7")
```

</details>

#### rejects per-view property disagreement with both declaration origins

- Declare span read-only on the Binary view and writable on the Unary view


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare span read-only on the Binary view and writable on the Unary view")
var other = v2_attr("span", v2_stored(true), "compiler.ast.Unary")
other.base.provenance = data_decl_provenance_v1(DataDeclOriginV1.Sdn, "unary.sdn", 9, "compiler.ast")
val diagnostics = v2_resolve_views([v2_attr("span", v2_stored()), other],
    v2_views(["compiler.ast.Binary", "compiler.ast.Unary"])).unwrap_err()
expect(diagnostics[0].message).to_contain("nodes.spl:1")
expect(diagnostics[0].message).to_contain("unary.sdn:9")
```

</details>

#### includes visibility restriction owners and phase in the digest

- Resolve an owner-restricted property with two different owners and two phases and compare the digests
   - Expected: first.schema_digest == second.schema_digest is false
   - Expected: v2_resolve([v2_attr("span", owner)]).unwrap().schema_digest == second.schema_digest is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve an owner-restricted property with two different owners and two phases and compare the digests")
var owner = v2_stored()
owner.visibility = DataVisibilityV2.Owner
owner.visibility_owner = "compiler.ast.Binary"
val first = v2_resolve([v2_attr("span", owner)]).unwrap()
owner.visibility_owner = "compiler.ast.Unary"
val second = v2_resolve([v2_attr("span", owner)]).unwrap()
expect(first.schema_digest == second.schema_digest).to_equal(false)
owner.phase = "analysis"
expect(v2_resolve([v2_attr("span", owner)]).unwrap().schema_digest == second.schema_digest).to_equal(false)
```

</details>

#### validates public and restricted visibility keys without guessing from provenance

- Set a visibility owner on a public property, omit it on a module property, then supply it
   - Expected: v2_resolve([v2_attr("span", property)]).is_err() is true
   - Expected: v2_resolve([v2_attr("span", property)]).is_err() is true
   - Expected: v2_resolve([v2_attr("span", property)]).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Set a visibility owner on a public property, omit it on a module property, then supply it")
var property = v2_stored()
property.visibility_owner = "compiler.ast"
expect(v2_resolve([v2_attr("span", property)]).is_err()).to_equal(true)
property.visibility_owner = ""
property.visibility = DataVisibilityV2.Module
expect(v2_resolve([v2_attr("span", property)]).is_err()).to_equal(true)
property.visibility_owner = "compiler.ast"
expect(v2_resolve([v2_attr("span", property)]).is_ok()).to_equal(true)
```

</details>

#### requires explicit mutation owners and forbids read-only write facts

- Declare a writable property with no mutation owner and a read-only property with a write effect
   - Expected: v2_resolve([v2_attr("span", property)]).is_err() is true
   - Expected: v2_resolve([v2_attr("span", property)]).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare a writable property with no mutation owner and a read-only property with a write effect")
var property = v2_stored(true)
property.mutation_owner = ""
expect(v2_resolve([v2_attr("span", property)]).is_err()).to_equal(true)
property = v2_stored()
property.write_effects = ["effects.io"]
expect(v2_resolve([v2_attr("span", property)]).is_err()).to_equal(true)
```

</details>

#### normalizes effect order and duplicates while retaining effect changes

- Resolve the same read effects reordered and duplicated, then with the effects removed
   - Expected: v2_resolve([v2_attr("span", property)]).unwrap().schema_digest equals `first.schema_digest`
   - Expected: v2_resolve([v2_attr("span", property)]).unwrap().schema_digest == first.schema_digest is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve the same read effects reordered and duplicated, then with the effects removed")
var property = v2_stored()
property.read_effects = ["effects.io", "effects.alloc", "effects.io"]
val first = v2_resolve([v2_attr("span", property)]).unwrap()
property.read_effects = ["effects.alloc", "effects.io"]
expect(v2_resolve([v2_attr("span", property)]).unwrap().schema_digest).to_equal(first.schema_digest)
property.read_effects = []
expect(v2_resolve([v2_attr("span", property)]).unwrap().schema_digest == first.schema_digest).to_equal(false)
```

</details>

#### retains computed getter and setter contracts without executing them

- Declare a computed property with a getter and a setter, then drop the setter
   - Expected: surface.properties[0].property.getter equals `compiler.ast.project_span`
   - Expected: surface.properties[0].property.setter equals `compiler.ast.replace_span`
   - Expected: v2_resolve([v2_attr("span", v2_stored()), v2_attr("derived", property)]).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare a computed property with a getter and a setter, then drop the setter")
var property = v2_computed(["span"])
property.writable = true
property.mutation_owner = "compiler.ast"
property.setter = "compiler.ast.replace_span"
val surface = v2_resolve([v2_attr("span", v2_stored()), v2_attr("derived", property)]).unwrap()
expect(surface.properties[0].property.getter).to_equal("compiler.ast.project_span")
expect(surface.properties[0].property.setter).to_equal("compiler.ast.replace_span")
property.setter = ""
expect(v2_resolve([v2_attr("span", v2_stored()), v2_attr("derived", property)]).is_err()).to_equal(true)
```

</details>

#### rejects stored accessors and computed initializer/default claims

- Give a stored property a getter, then give a computed property a default expression
   - Expected: v2_resolve([v2_attr("span", property)]).is_err() is true
   - Expected: v2_resolve([computed]).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Give a stored property a getter, then give a computed property a default expression")
var property = v2_stored()
property.getter = "compiler.ast.get_span"
expect(v2_resolve([v2_attr("span", property)]).is_err()).to_equal(true)
var computed = v2_attr("span", v2_computed([]))
computed.base.requiredness = DataRequirednessV1.Defaulted
computed.base.default_value = "make_span()"
expect(v2_resolve([computed]).is_err()).to_equal(true)
```

</details>

#### validates forwarding target type, mutability and dependency binding

- Forward an alias to a span target of matching mutability, then of differing mutability and type, then to a missing target
   - Expected: valid.properties[0].property.dependencies equals `["span"]`
   - Expected: v2_resolve([v2_attr("span", v2_stored()), v2_attr("alias", v2_forward("span", true))]).is_err() is true
   - Expected: v2_resolve([v2_attr("alias", v2_forward("missing"))]).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Forward an alias to a span target of matching mutability, then of differing mutability and type, then to a missing target")
val valid = v2_resolve([v2_attr("span", v2_stored(true)), v2_attr("alias", v2_forward("span", true))]).unwrap()
expect(valid.properties[0].property.dependencies).to_equal(["span"])
expect(v2_resolve([v2_attr("span", v2_stored()), v2_attr("alias", v2_forward("span", true))]).is_err()).to_equal(true)
expect(v2_resolve([v2_attr("span", v2_stored()),
    v2_attr("alias", v2_forward("span"), "compiler.ast.Binary", "compiler.RegionId")]).is_err()).to_equal(true)
expect(v2_resolve([v2_attr("alias", v2_forward("missing"))]).is_err()).to_equal(true)
```

</details>

#### rejects dependencies that do not apply to every view

- Compute a property from span, which exists only on the Unary view, while two views are declared


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compute a property from span, which exists only on the Unary view, while two views are declared")
val declarations = [v2_attr("span", v2_stored(), "compiler.ast.Unary"),
    v2_attr("derived", v2_computed(["span"]))]
val diagnostics = v2_resolve_views(declarations,
    v2_views(["compiler.ast.Binary", "compiler.ast.Unary"])).unwrap_err()
expect(diagnostics[0].message).to_contain("does not apply")
```

</details>

#### rejects direct, indirect and forwarding dependency cycles

- Declare a self-dependency, a two-attribute dependency loop and a two-attribute forwarding loop
   - Expected: v2_resolve([v2_attr("span", v2_computed(["span"]))]).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare a self-dependency, a two-attribute dependency loop and a two-attribute forwarding loop")
expect(v2_resolve([v2_attr("span", v2_computed(["span"]))]).is_err()).to_equal(true)
expect(v2_resolve([v2_attr("left", v2_computed(["right"])),
    v2_attr("right", v2_computed(["left"]))]).is_err()).to_equal(true)
expect(v2_resolve([v2_attr("left", v2_forward("right")),
    v2_attr("right", v2_forward("left"))]).is_err()).to_equal(true)
```

</details>

#### resolves a reverse canonical dependency chain and rejects its back edge

- Chain 95 computed properties onto a stored tail, then point the tail back at the head
   - Expected: surface.properties.len() equals `96)  # oracle: 95 computed properties plus the stored tail n1095`
   - Expected: surface.properties[0].property.dependencies equals `["n1001"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Chain 95 computed properties onto a stored tail, then point the tail back at the head")
var declarations: [DataAttrDeclV2] = []
var index = 0
while index < 95:
    val name = "n" + (1000 + index).to_string()
    val next_name = "n" + (1001 + index).to_string()
    declarations.push(v2_attr(name, v2_computed([next_name])))
    index = index + 1
declarations.push(v2_attr("n1095", v2_stored()))
val surface = v2_resolve(declarations).unwrap()
expect(surface.properties.len()).to_equal(96)  # oracle: 95 computed properties plus the stored tail n1095
expect(surface.properties[0].property.dependencies).to_equal(["n1001"])
declarations[95] = v2_attr("n1095", v2_computed(["n1000"]))
val diagnostics = v2_resolve(declarations).unwrap_err()
expect(diagnostics[0].message).to_contain("cycle")
```

</details>

#### bounds SPL arguments, authority owners and implicit forwarding dependencies

- Exceed the type argument limit, the forwarding dependency limit and the authority owner limit one at a time


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Exceed the type argument limit, the forwarding dependency limit and the authority owner limit one at a time")
var arguments: [text] = []
var dependencies: [text] = []
var index = 0
while index < 257:
    arguments.push("T")
    if index < 256:
        dependencies.push("d" + index.to_string())
    index = index + 1
var decl = v2_attr("span", v2_stored())
decl.base.type_ref.args = arguments
expect(v2_resolve([decl]).unwrap_err()[0].message).to_contain("argument limit")
var forward = v2_forward("target")
forward.dependencies = dependencies
expect(v2_resolve([v2_attr("alias", forward)]).unwrap_err()[0].message).to_contain("normalized dependency limit")
var owners: [text] = []
index = 0
while index < 4097:
    owners.push("compiler.ast")
    index = index + 1
val authority = data_schema_authority_v1("compiler.ast", owners)
expect(data_schema_resolve_v2(authority, [], [], []).unwrap_err()[0].message).to_contain("input limit")
```

</details>

#### bounds Unicode default expressions by UTF-8 bytes rather than code points

- Build a default expression of exactly 64 KiB from two-byte characters, then add one byte
   - Expected: expression.byte_len() equals `65536)  # oracle: "é" is 2 bytes and 15 doublings give 2 * 2^15 = 64 KiB, the... (full value in folded executable source)`
   - Expected: v2_resolve([decl]).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build a default expression of exactly 64 KiB from two-byte characters, then add one byte")
var expression = "é"
for index in 0..15:
    expression = expression + expression
expect(expression.byte_len()).to_equal(65536)  # oracle: "é" is 2 bytes and 15 doublings give 2 * 2^15 = 64 KiB, the documented limit
var decl = v2_attr("span", v2_stored())
decl.base.requiredness = DataRequirednessV1.Defaulted
decl.base.default_value = expression
expect(v2_resolve([decl]).is_ok()).to_equal(true)
decl.base.default_value = expression + "a"
expect(v2_resolve([decl]).unwrap_err()[0].message).to_contain("64 KiB")
```

</details>

#### keeps declaration and view ordering out of semantic identity

- Resolve the same declarations and views in two different orders
   - Expected: first.schema_digest equals `second.schema_digest`
   - Expected: first.base.attrs[0].id.ordinal equals `1)  # oracle: attribute a sorts first in canonical-name order`
   - Expected: first.base.attrs[1].id.ordinal equals `2)  # oracle: attribute b sorts second in canonical-name order`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve the same declarations and views in two different orders")
val a = v2_attr("a", v2_stored())
val b = v2_attr("b", v2_stored())
val first = v2_resolve_views([a, b], v2_views(["compiler.ast.Binary", "compiler.ast.Empty"])).unwrap()
val second = v2_resolve_views([b, a], v2_views(["compiler.ast.Empty", "compiler.ast.Binary"])).unwrap()
expect(first.schema_digest).to_equal(second.schema_digest)
expect(first.base.attrs[0].id.ordinal).to_equal(1)  # oracle: attribute a sorts first in canonical-name order
expect(first.base.attrs[1].id.ordinal).to_equal(2)  # oracle: attribute b sorts second in canonical-name order
```

</details>

#### refuses ambiguous flat type and alias spellings instead of merging them

- Resolve flat type arguments and alias targets that contain delimiter characters
   - Expected: v2_resolve([bad]).is_err() is true
   - Expected: v2_resolve([bad]).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve flat type arguments and alias targets that contain delimiter characters")
var bad = v2_attr("value", v2_stored(), "compiler.ast.Binary", "compiler.Box")
bad.base.type_ref.args = ["A,B"]
expect(v2_resolve([bad]).is_err()).to_equal(true)
bad.base.type_ref.args = ["A<B>"]
expect(v2_resolve([bad]).is_err()).to_equal(true)
val aliases = [data_type_alias_v1("Alias", "A,B")]
expect(data_schema_resolve_v2(data_schema_authority_v1("compiler.ast", ["compiler.ast"]),
    v2_views(["compiler.ast.Binary"]), [v2_attr("value", v2_stored())], aliases).is_err()).to_equal(true)
```

</details>

#### normalizes explicit computed accessor contracts equally from SPL and SDN

- Express the same computed getter in SPL and in SDN, then give the SDN getter a non-text value
   - Expected: v2_sdn_resolve(computed).unwrap().schema_digest equals `source.schema_digest`
   - Expected: v2_sdn_resolve(computed.replace("getter: compiler.ast.project_span", "getter: 3")).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Express the same computed getter in SPL and in SDN, then give the SDN getter a non-text value")
val computed = v2_sdn_fixture().replace("kind: stored", "kind: computed\n                        getter: compiler.ast.project_span")
val source = v2_resolve([v2_attr("source_span", v2_computed([]))]).unwrap()
expect(v2_sdn_resolve(computed).unwrap().schema_digest).to_equal(source.schema_digest)
expect(v2_sdn_resolve(computed.replace("getter: compiler.ast.project_span", "getter: 3")).is_err()).to_equal(true)
```

</details>

#### rejects missing explicit effect lists, unknown keys and unsupported versions

- Remove the read_effects list, add an unknown key, then change the schema version
   - Expected: v2_sdn_resolve(v2_sdn_fixture().replace("                        read_effects: []\n", "")).is_err() is true
   - Expected: v2_sdn_resolve(v2_sdn_fixture().replace("phase: core", "phase: core\n                        mystery: true")).is_err() is true
   - Expected: v2_sdn_resolve(v2_sdn_fixture().replace("simple.data-policy/v2", "simple.data-policy/v1")).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Remove the read_effects list, add an unknown key, then change the schema version")
expect(v2_sdn_resolve(v2_sdn_fixture().replace("                        read_effects: []\n", "")).is_err()).to_equal(true)
expect(v2_sdn_resolve(v2_sdn_fixture().replace("phase: core", "phase: core\n                        mystery: true")).is_err()).to_equal(true)
expect(v2_sdn_resolve(v2_sdn_fixture().replace("simple.data-policy/v2", "simple.data-policy/v1")).is_err()).to_equal(true)
```

</details>

#### rejects malformed scalar, list and mapping shapes and duplicate keys

- Break the scalar, list, mapping and duplicate-key shapes of the SDN input
   - Expected: v2_sdn_resolve(fixture.replace("writable: false", "writable: 3")).is_err() is true
   - Expected: v2_sdn_resolve(fixture.replace("read_effects: []", "read_effects: [3]")).is_err() is true
   - Expected: v2_sdn_resolve(fixture.replace("phase: core", "phase: core\n                        phase: analysis")).is_err() is true
   - Expected: v2_sdn_resolve("data_policy: []\n").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Break the scalar, list, mapping and duplicate-key shapes of the SDN input")
val fixture = v2_sdn_fixture()
expect(v2_sdn_resolve(fixture.replace("writable: false", "writable: 3")).is_err()).to_equal(true)
expect(v2_sdn_resolve(fixture.replace("read_effects: []", "read_effects: [3]")).is_err()).to_equal(true)
expect(v2_sdn_resolve(fixture.replace("phase: core", "phase: core\n                        phase: analysis")).is_err()).to_equal(true)
expect(v2_sdn_resolve("data_policy: []\n").is_err()).to_equal(true)
```

</details>

#### accepts an explicit SDN fieldless view and rejects missing attributes

- Read an SDN view with empty attributes, then the same view with no attributes key
   - Expected: surface.views[0].name equals `compiler.ast.Empty`
   - Expected: surface.base.attrs.len() equals `0)  # oracle: an SDN fieldless view declares no attributes`
   - Expected: v2_sdn_resolve(empty.replace("            attributes: {}\n", "")).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read an SDN view with empty attributes, then the same view with no attributes key")
val empty = "data_policy:\n    schema: simple.data-policy/v2\n    declarations:\n        empty:\n            tree: compiler.ast\n            view: compiler.ast.Empty\n            attributes: {}\n"
val surface = v2_sdn_resolve(empty).unwrap()
expect(surface.views[0].name).to_equal("compiler.ast.Empty")
expect(surface.base.attrs.len()).to_equal(0)  # oracle: an SDN fieldless view declares no attributes
expect(v2_sdn_resolve(empty.replace("            attributes: {}\n", "")).is_err()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 25 |
| Active scenarios | 25 |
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

- Canonical SPipe generation for source `a44562626f253cdcbc5a67b0af27aaf9db72d6dd4a711b406fd3408f17308bd1`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `a44562626f253cdcbc5a67b0af27aaf9db72d6dd4a711b406fd3408f17308bd1`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `a44562626f253cdcbc5a67b0af27aaf9db72d6dd4a711b406fd3408f17308bd1`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/data/data_schema_resolver_v2_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/data_schema_resolver_v2_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/data_schema_resolver_v2_spec.spl:112:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains explicitly declared fieldless views in the semantic identity' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/data_schema_resolver_v2_spec.spl:123:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'resolves equivalent SPL and SDN input through one base authority' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/data_schema_resolver_v2_spec.spl:132:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'unions matching dual declarations and retains both provenances' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/data/data_schema_resolver_v2_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
