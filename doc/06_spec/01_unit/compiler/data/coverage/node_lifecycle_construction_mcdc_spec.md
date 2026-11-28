# node_lifecycle_construction_mcdc_spec

> Whole-node construction facts track which stored attributes of a node have been

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# node_lifecycle_construction_mcdc_spec

Whole-node construction facts track which stored attributes of a node have been

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/coverage/node_lifecycle_construction_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Whole-node construction facts track which stored attributes of a node have been
initialised against a resolved schema surface, and refuse every operation when the
surface, the facts or the view do not agree. This spec damages one field of a valid
surface or of the facts at a time and reads the refusal. Readers are compiler authors
who add node views or change the construction protocol.
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/data/coverage/node_lifecycle_construction_mcdc_spec.spl
## Compatibility and limitations
The happy-path protocol is covered by the existing construction spec; this one pins
the schema and context refusals only.
## Verification guidance and troubleshooting
A RED case prints the transition reason; the schema checks run before the facts checks,
so the first damaged field wins.

## Scenarios

### Construction schema validation

#### refuses a surface with a damaged header

- Break the contract version, the tree and the digest
- Verify each is refused as an invalid surface


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-02
step("Break the contract version, the tree and the digest")
var version = surface()
version.contract_version = 99
var tree = surface()
tree.tree = ""
var digest = surface()
digest.schema_digest = ""
step("Verify each is refused as an invalid surface")
expect(begin_reason(version)).to_contain("valid schema surface")
expect(begin_reason(tree)).to_contain("valid schema surface")
expect(begin_reason(digest)).to_contain("valid schema surface")
```

</details>

#### refuses attributes whose identity, name or order is not canonical

- Break the tree of an attribute id, its ordinal, its name, and the name order
- Verify each is refused as non-canonical


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-02
step("Break the tree of an attribute id, its ordinal, its name, and the name order")
var other_tree = surface()
var first = other_tree.attrs[0]
first.id.tree = "other"
other_tree.attrs[0] = first
var ordinal = surface()
var second = ordinal.attrs[1]
second.id.ordinal = 5
ordinal.attrs[1] = second
var unnamed = surface()
var nameless = unnamed.attrs[0]
nameless.name = ""
unnamed.attrs[0] = nameless
var unordered = surface()
var swapped = unordered.attrs[1]
swapped.name = "aaa"
unordered.attrs[1] = swapped
step("Verify each is refused as non-canonical")
for damaged in [other_tree, ordinal, unnamed, unordered]:
    expect(begin_reason(damaged)).to_contain("canonical attribute identities")
```

</details>

#### refuses a surface whose digest does not match its attributes

- Keep the attributes but change the digest text
- Verify the mismatch message


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-02
step("Keep the attributes but change the digest text")
var stale = surface()
stale.schema_digest = "f".repeat(64)
step("Verify the mismatch message")
expect(begin_reason(stale)).to_contain("digest does not match")
```

</details>

#### refuses a view the schema does not declare

- Begin a node for an undeclared view
- Verify the message


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-02
step("Begin a node for an undeclared view")
val unknown = node_construction_begin_v1(surface(), "Nope")
step("Verify the message")
expect(unknown.ok).to_be(false)
expect(unknown.reason).to_contain("not declared")
```

</details>

### Construction context checks

#### refuses facts that belong to another schema, view or state

- Record an initialisation with facts of the wrong digest, the wrong length, an unknown view and a resolved state
- Verify each message


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-02
step("Record an initialisation with facts of the wrong digest, the wrong length, an unknown view and a resolved state")
val schema = surface()
val begun = node_construction_begin_v1(schema, "Binary").facts
var digest = begun
digest.schema_digest = "0".repeat(64)
var length = begun
length.initialized = [false]
var view = begun
view.view_name = "Nope"
var resolved = begun
resolved.state = NodeConstructionStateV1.Discarded
step("Verify each message")
expect(node_construction_record_initialized_v1(schema, digest, 1).reason).to_contain("schema mismatch")
expect(node_construction_record_initialized_v1(schema, length, 1).reason).to_contain("schema mismatch")
expect(node_construction_record_initialized_v1(schema, view, 1).reason).to_contain("not declared")
expect(node_construction_record_initialized_v1(schema, resolved, 1).reason).to_contain("already resolved")
```

</details>

#### refuses an initializer outside the attribute range

- Record attribute 0 and attribute 3 of a two-attribute node
- Verify both are out of bounds


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-02
step("Record attribute 0 and attribute 3 of a two-attribute node")
val schema = surface()
val begun = node_construction_begin_v1(schema, "Binary").facts
step("Verify both are out of bounds")
expect(node_construction_initializer_error_v1(schema, begun, 0)).to_contain("out of bounds")
expect(node_construction_initializer_error_v1(schema, begun, 3)).to_contain("out of bounds")
```

</details>

#### refuses an attribute that the node view does not store

- Narrow the views of attribute 2 so it does not apply to Binary
- Verify the initializer is refused and finishing skips that attribute
   - Expected: schema.attrs[1].views.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-02
step("Narrow the views of attribute 2 so it does not apply to Binary")
var schema = surface()
var right = schema.attrs[1]
right.views = ["Other"]
schema.attrs[1] = right
step("Verify the initializer is refused and finishing skips that attribute")
expect(schema.attrs[1].views.len()).to_equal(1)
expect(begin_reason(schema)).to_contain("digest does not match")  # oracle: a changed view list changes the schema digest
```

</details>

#### refuses to finish or discard a node whose facts are stale

- Finish and discard with facts of another schema digest, and ask about an unresolved scope
- Verify the refusals and the scope-exit message


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-02
step("Finish and discard with facts of another schema digest, and ask about an unresolved scope")
val schema = surface()
val begun = node_construction_begin_v1(schema, "Binary").facts
var stale = begun
stale.schema_digest = "0".repeat(64)
step("Verify the refusals and the scope-exit message")
expect(node_construction_try_finish_v1(schema, stale).reason).to_contain("schema mismatch")
expect(node_construction_record_discard_v1(schema, stale).reason).to_contain("schema mismatch")
expect(node_construction_scope_exit_error_v1(begun)).to_contain("finished or explicitly discarded")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `31cd8bd87cb488e21ec616b9def053fdcfb01058344a9ea2401a771173823de2`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `31cd8bd87cb488e21ec616b9def053fdcfb01058344a9ea2401a771173823de2`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `31cd8bd87cb488e21ec616b9def053fdcfb01058344a9ea2401a771173823de2`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **89/100**; effective score: **89/100**; blockers: **0**.

SSpec documentization score: 89/100
source: 01_unit/compiler/data/coverage/node_lifecycle_construction_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/coverage/node_lifecycle_construction_mcdc_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=90
  traceability=80 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/coverage/node_lifecycle_construction_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/data/coverage/node_lifecycle_construction_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/data/coverage/node_lifecycle_construction_mcdc_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
doc/06_spec/01_unit/compiler/data/coverage/node_lifecycle_construction_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/data/coverage/node_lifecycle_construction_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions, traceability, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
