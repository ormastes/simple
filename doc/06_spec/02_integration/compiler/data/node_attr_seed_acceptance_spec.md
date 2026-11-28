# node_attr_seed_acceptance_spec

> Proves the Rust seed accepts the node-attribute surface syntax without a compile

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# node_attr_seed_acceptance_spec

Proves the Rust seed accepts the node-attribute surface syntax without a compile

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/data/node_attr_seed_acceptance_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Proves the Rust seed accepts the node-attribute surface syntax without a compile
error: `@node_tree` classes, `@attr_storage` class hints and field pins, and the
`compiler.ast` SDN data-policy rule file. The seed does not implement the
storage; the pure-Simple compiler does. Readers are bootstrap maintainers.
Category: Infrastructure.
## Operator workflow
bin/simple test test/02_integration/compiler/data/node_attr_seed_acceptance_spec.spl
## Compatibility and limitations
Seed interpreter lane only. Acceptance is parse/load, not storage behaviour.
## Verification guidance and troubleshooting
A RED here means a seed regression on annotation syntax; fix the seed parser,
never remove the annotation from the compiler sources.

## Scenarios

### seed acceptance of node attribute annotations

#### loads an annotated @node_tree class with class hint and field pins

- Construct an instance of a class carrying a class-level storage hint and per-field pins
- Read every field back to show the annotations did not change the class layout
   - Expected: n.span equals `3)  # oracle: the span value passed to the constructor above`
   - Expected: n.op equals `7)  # oracle: the op value passed to the constructor above`
   - Expected: n.inferred equals `t`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-ATTR-04
step("Construct an instance of a class carrying a class-level storage hint and per-field pins")
val n = SeedAcceptNode(inferred: "t", span: 3, op: 7)
step("Read every field back to show the annotations did not change the class layout")
expect(n.span).to_equal(3)  # oracle: the span value passed to the constructor above
expect(n.op).to_equal(7)  # oracle: the op value passed to the constructor above
expect(n.inferred).to_equal("t")
```

</details>

#### loads the committed generated @node_tree view

- Construct the committed generated binary-expression view over node 0
- Read the node id back from the loaded view
   - Expected: v.node equals `0)  # oracle: the node id passed to the constructor above`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-ATTR-25
step("Construct the committed generated binary-expression view over node 0")
val v = BinaryExprView(node: 0)
step("Read the node id back from the loaded view")
expect(v.node).to_equal(0)  # oracle: the node id passed to the constructor above
```

</details>

#### parses the compiler.ast SDN data-policy rule file without error

- Read the committed compiler.ast data-policy rule file
- Parse it with the shared SDN parser and check the data_policy root is present
   - Expected: root.get("data_policy").? is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-ATTR-04
step("Read the committed compiler.ast data-policy rule file")
val text = file_read("config/data_policy/compiler_ast_binary_expr.sdn")
step("Parse it with the shared SDN parser and check the data_policy root is present")
match parse_with_spans_and_issues(text):
    case Ok((root, _spans, _issues)):
        expect(root.get("data_policy").?).to_equal(true)
    case Err(e):
        fail("SDN rule file rejected: {e}")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-ATTR-04`
- `REQ-ATTR-25`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `62d8cb84b75eeaa630181a01f0ba477c855ae4a5d6165ac2375aa8848911a18e`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `62d8cb84b75eeaa630181a01f0ba477c855ae4a5d6165ac2375aa8848911a18e`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `62d8cb84b75eeaa630181a01f0ba477c855ae4a5d6165ac2375aa8848911a18e`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 02_integration/compiler/data/node_attr_seed_acceptance_spec.spl
mirror: doc/06_spec/02_integration/compiler/data/node_attr_seed_acceptance_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
02_integration/compiler/data/node_attr_seed_acceptance_spec.spl:38:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'loads an annotated @node_tree class with class hint and field pins' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/data/node_attr_seed_acceptance_spec.spl:47:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'loads the committed generated @node_tree view' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/data/node_attr_seed_acceptance_spec.spl:54:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'parses the compiler.ast SDN data-policy rule file without error' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/02_integration/compiler/data/node_attr_seed_acceptance_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
