# ast_pool_snapshot_v1_mcdc_spec

> The AST pool snapshot keeps a parsed module as a packed, digest-checked blob that can

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# ast_pool_snapshot_v1_mcdc_spec

The AST pool snapshot keeps a parsed module as a packed, digest-checked blob that can

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/frontend/coverage/ast_pool_snapshot_v1_mcdc_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
The AST pool snapshot keeps a parsed module as a packed, digest-checked blob that can
be turned back into a module, published once per module through a write-once phase
cell, and selected by a compiler.ast data-policy rule. Readers are driver authors who
adopt the snapshot and must know every refusal. This spec drives a one-function source
so it stays fast; the real-file round trip is the integration spec.
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/frontend/coverage/ast_pool_snapshot_v1_mcdc_spec.spl
## Compatibility and limitations
Measured 66.7% decisions / 0% conditions, below the 95% target. Four refusals (a dead pool capture,
an encoder that returns nothing, an invalid blob, a missing body digest) are not produced by any
source the parser accepts and are not asserted; whether they are dead code is an open owner question.
## Verification guidance and troubleshooting
A RED materialise scenario names the check that fired: source key, blob validity or body
digest. A RED rule scenario names the storage token the resolver returned.

## Scenarios

### AST storage selection

#### defaults to the boxed tree and switches only for a compiler.ast rule

- Resolve with no rules, a column tag, a direct tag, an unsupported token and an SDN rule
- Verify the storage codes and the refusal
   - Expected: ast_tree_storage_code_v1(none.unwrap()) equals `1)  # oracle: Boxed is code 1`
   - Expected: ast_tree_storage_code_v1(column.unwrap()) equals `2)  # oracle: PoolSnapshot is code 2`
   - Expected: ast_tree_storage_code_v1(direct.unwrap()) equals `1`
   - Expected: ast_tree_storage_code_v1(sdn.unwrap()) equals `2`
   - Expected: ast_tree_storage_code_v1(other_tree.unwrap()) equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SNAPSHOT-01
step("Resolve with no rules, a column tag, a direct tag, an unsupported token and an SDN rule")
val none = ast_tree_storage_resolve_v1([])
val column = ast_tree_storage_resolve_v1(tag("compiler.ast.Module", "column"))
val direct = ast_tree_storage_resolve_v1(tag("compiler.ast.Module", "direct"))
val bad = ast_tree_storage_resolve_v1(tag("compiler.ast.Module", "sparse_hash"))
val sdn = ast_tree_storage_from_sdn_v1(sdn_rule("column", "compiler.ast"), "build.sdn")
val other_tree = ast_tree_storage_from_sdn_v1(sdn_rule("column", "compiler.hir"), "build.sdn")
step("Verify the storage codes and the refusal")
expect(ast_tree_storage_code_v1(none.unwrap())).to_equal(1)  # oracle: Boxed is code 1
expect(ast_tree_storage_code_v1(column.unwrap())).to_equal(2)  # oracle: PoolSnapshot is code 2
expect(ast_tree_storage_code_v1(direct.unwrap())).to_equal(1)
expect(bad.unwrap_err()).to_contain("sparse_hash")
expect(ast_tree_storage_code_v1(sdn.unwrap())).to_equal(2)
expect(ast_tree_storage_code_v1(other_tree.unwrap())).to_equal(1)
```

</details>

#### reports a malformed SDN document and a conflicting rule as errors

- Resolve from broken SDN text and from two conflicting pins
- Verify both are errors


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SNAPSHOT-01
step("Resolve from broken SDN text and from two conflicting pins")
val broken = ast_tree_storage_from_sdn_v1("data_policy: [unclosed", "build.sdn")
val at = data_decl_provenance_v1(DataDeclOriginV1.Spl, "spec.spl", 1, "spec")
val conflict = ast_tree_storage_resolve_v1([
    data_policy_rule_v1(DataPolicyKindV1.Layout, "compiler.ast.Module.nodes", DataRuleSpecificityV1.ExactSite,
        DataRuleStrengthV1.Pin, "column", false, at),
    data_policy_rule_v1(DataPolicyKindV1.Layout, "compiler.ast.Module.nodes", DataRuleSpecificityV1.ExactSite,
        DataRuleStrengthV1.Pin, "direct", false, at)])
step("Verify both are errors")
expect(broken.unwrap_err()).to_contain("SDN parse error")
expect(conflict.unwrap_err()).to_contain("conflicts with")
```

</details>

### AST pool snapshot round trip

#### parses a small module into a digest-checked blob and materialises it

- Parse the one-function source and materialise the snapshot
- Verify the snapshot facts and the restored module
   - Expected: snap.digest.len() equals `64)  # oracle: SHA-256 lower hex`
   - Expected: built.unwrap().functions.len() equals `1)  # oracle: one fn in the source`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SNAPSHOT-02
step("Parse the one-function source and materialise the snapshot")
val snap = tiny_snapshot("tiny_a")
val built = ast_pool_snapshot_materialise_v1(snap)
step("Verify the snapshot facts and the restored module")
expect(snap.node_count).to_be_greater_than(0)
expect(snap.bytes.len()).to_be_greater_than(0)
expect(snap.digest.len()).to_equal(64)  # oracle: SHA-256 lower hex
expect(built.is_ok()).to_be(true)
expect(built.unwrap().functions.len()).to_equal(1)  # oracle: one fn in the source
```

</details>

#### refuses a snapshot whose source, blob or digest was altered

- Alter the source text, truncate the blob, and replace the digest
- Verify each refusal names its check


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SNAPSHOT-02
step("Alter the source text, truncate the blob, and replace the digest")
val snap = tiny_snapshot("tiny_b")
val edited = AstPoolSnapshotV1(module: snap.module, path: snap.path, source: snap.source + "\n# edit\n",
    source_key: snap.source_key, bytes: snap.bytes, node_count: snap.node_count, digest: snap.digest,
    parse_us: snap.parse_us, encode_us: snap.encode_us)
val broken_blob = AstPoolSnapshotV1(module: snap.module, path: snap.path, source: snap.source,
    source_key: snap.source_key, bytes: [0u8, 1u8, 2u8], node_count: snap.node_count, digest: snap.digest,
    parse_us: snap.parse_us, encode_us: snap.encode_us)
val wrong_digest = AstPoolSnapshotV1(module: snap.module, path: snap.path, source: snap.source,
    source_key: snap.source_key, bytes: snap.bytes, node_count: snap.node_count, digest: "0".repeat(64),
    parse_us: snap.parse_us, encode_us: snap.encode_us)
step("Verify each refusal names its check")
expect(ast_pool_snapshot_materialise_v1(edited).unwrap_err()).to_contain("source text differs")
expect(ast_pool_snapshot_materialise_v1(broken_blob).unwrap_err()).to_contain("does not validate")
expect(ast_pool_snapshot_materialise_v1(wrong_digest).unwrap_err()).to_contain("body digest differs")
```

</details>

### AST snapshot store

#### publishes once, reads back, and refuses a second publish or an unknown read

- Publish a snapshot, publish it again, read it, and read an unpublished module
- Verify the digest, the refusal and the cell key
   - Expected: ast_snapshot_store_get_v1(published, snap.module).unwrap().digest equals `snap.digest`
   - Expected: ast_snapshot_cell_key_v1("m") equals `ast:m`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SNAPSHOT-03
step("Publish a snapshot, publish it again, read it, and read an unpublished module")
val snap = tiny_snapshot("tiny_c")
val store = ast_snapshot_store_new_v1()
val published = ast_snapshot_store_publish_v1(store, snap).unwrap()
val again = ast_snapshot_store_publish_v1(published, snap)
step("Verify the digest, the refusal and the cell key")
expect(ast_snapshot_store_get_v1(published, snap.module).unwrap().digest).to_equal(snap.digest)
expect(again.unwrap_err()).to_contain("already published")
expect(ast_snapshot_store_get_v1(store, "never").unwrap_err()).to_contain("is not published")
expect(ast_snapshot_cell_key_v1("m")).to_equal("ast:m")
```

</details>

#### lets a consumer wait on an unpublished module and read a published one

- Await a module that has no cell yet, publish it, then await again
- Verify waiting, then ready with the frozen digest
   - Expected: phase_await_outcome_code_v1(waiting.1) equals `1`
   - Expected: phase_await_outcome_code_v1(ready.1) equals `2`
   - Expected: phase_await_value_v1(ready.1) equals `snap.digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SNAPSHOT-03
step("Await a module that has no cell yet, publish it, then await again")
val snap = tiny_snapshot("tiny_d")
val store = ast_snapshot_store_new_v1()
val waiting = ast_snapshot_store_await_v1(store, "hir:tiny_d", snap.module).unwrap()
val published = ast_snapshot_store_publish_v1(waiting.0, snap).unwrap()
val ready = ast_snapshot_store_await_v1(published, "hir:other", snap.module).unwrap()
step("Verify waiting, then ready with the frozen digest")
expect(phase_await_outcome_code_v1(waiting.1)).to_equal(1)
expect(phase_await_outcome_code_v1(ready.1)).to_equal(2)
expect(phase_await_value_v1(ready.1)).to_equal(snap.digest)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `5f7f80d99c02b37735fe4d979d83dee19569449b3ad056920755e4b9532fe752`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `5f7f80d99c02b37735fe4d979d83dee19569449b3ad056920755e4b9532fe752`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `5f7f80d99c02b37735fe4d979d83dee19569449b3ad056920755e4b9532fe752`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **85/100**; effective score: **85/100**; blockers: **0**.

SSpec documentization score: 85/100
source: 01_unit/compiler/frontend/coverage/ast_pool_snapshot_v1_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/frontend/coverage/ast_pool_snapshot_v1_mcdc_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=80 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/frontend/coverage/ast_pool_snapshot_v1_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/frontend/coverage/ast_pool_snapshot_v1_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 5 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/frontend/coverage/ast_pool_snapshot_v1_mcdc_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
doc/06_spec/01_unit/compiler/frontend/coverage/ast_pool_snapshot_v1_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/frontend/coverage/ast_pool_snapshot_v1_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, traceability
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
