# ast_attr_apply_sdn_spec

> Applies the `s_val` node attribute (expression text) to the REAL compiler AST

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# ast_attr_apply_sdn_spec

Applies the `s_val` node attribute (expression text) to the REAL compiler AST

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/data/ast_attr_apply_sdn_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Applies the `s_val` node attribute (expression text) to the REAL compiler AST
pool and selects node-attribute placement from SDN `data_policy.rules`, either
passed directly or read from the file named by SIMPLE_NODE_ATTR_SDN at
`expr_reset`. Every placement must leave the parse identical to the off parse.
Readers are compiler authors and storage owners.
Category: Infrastructure.
## Operator workflow
bin/simple test test/02_integration/compiler/data/ast_attr_apply_sdn_spec.spl
Companion spec (extra placement, layouts): ast_attr_apply_spec.spl.
## Compatibility and limitations
Interpreter lane. Default off builds no store. The rule file is written under
`build/`.
## Verification guidance and troubleshooting
A parse fingerprint mismatch between off and on means a store or rule changed
a parse result.
## Lifecycle links
Research: doc/01_research/local/node_attributes.md
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
Architecture: doc/04_architecture/compiler/node_attributes.md
Design: doc/05_design/compiler/node_attributes.md
Requirements: doc/02_requirements/feature/node_attributes.md (REQ-006, REQ-010, REQ-012)

## Scenarios

### s_val applied to the real AST

#### answers identical text and presence on column and sparse hash and switches back

- Parse with s_val on each placement in turn and compare with the off parse
   - Expected: expr_attr_s_val_present() equals `-1)  # oracle: -1 means no store was built (switch off`
   - Expected: parse_fixed_with(cfg) equals `off_fp`
   - Expected: strs() equals `off_strs`
   - Expected: expr_attr_s_val_present() equals `nonempty(off_strs)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-APPLY-04 REQ-006
step("Parse with s_val on each placement in turn and compare with the off parse")
val off_fp = parse_fixed_with("")
val off_strs = strs()
expect(expr_attr_s_val_present()).to_equal(-1)  # oracle: -1 means no store was built (switch off)
for cfg in ["s_val=column", "s_val=sparse_hash", "s_val=direct", "s_val=sparse_hash", "s_val=column"]:
    expect(parse_fixed_with(cfg)).to_equal(off_fp)
    expect(strs()).to_equal(off_strs)
    if cfg != "s_val=direct":
        expect(expr_attr_s_val_present()).to_equal(nonempty(off_strs))
```

</details>

#### applies extra and s_val together with the same fingerprint

- Parse with extra and s_val both switched
   - Expected: parse_fixed_with("extra=sparse_hash,s_val=column") equals `off_fp`
   - Expected: expr_attr_extra_placement() equals `sparse_hash`
   - Expected: expr_attr_s_val_placement() equals `column`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-006
step("Parse with extra and s_val both switched")
val off_fp = parse_fixed_with("")
expect(parse_fixed_with("extra=sparse_hash,s_val=column")).to_equal(off_fp)
expect(expr_attr_extra_placement()).to_equal("sparse_hash")
expect(expr_attr_s_val_placement()).to_equal("column")
```

</details>

### node attribute placement selected by an SDN rule

#### places extra and s_val from site rules with the same parse as off

- Apply a sparse_hash rule for extra and a column rule for s_val
   - Expected: expr_attr_apply_sdn(SDN_EXTRA_HASH + "        sval_col:\n            site: \"compiler.ast.Expr.s_val\"\n            layout: \"column\"\n            pin: false\n", "cfg.sdn", "").is_ok() is true
   - Expected: expr_attr_extra_placement() equals `sparse_hash`
   - Expected: expr_attr_s_val_placement() equals `column`
   - Expected: parse_fingerprint() equals `off_fp`
   - Expected: extras() equals `off_extras`
   - Expected: strs() equals `off_strs`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SDN-01 REQ-010
val off_fp = parse_fixed_with("")
val off_extras = extras()
val off_strs = strs()
step("Apply a sparse_hash rule for extra and a column rule for s_val")
expect(expr_attr_apply_sdn(SDN_EXTRA_HASH + "        sval_col:\n            site: \"compiler.ast.Expr.s_val\"\n            layout: \"column\"\n            pin: false\n", "cfg.sdn", "").is_ok()).to_equal(true)
expect(expr_attr_extra_placement()).to_equal("sparse_hash")
expect(expr_attr_s_val_placement()).to_equal("column")
env_set("SIMPLE_NODE_ATTR", "")
parse_fixed_input()
expect(parse_fingerprint()).to_equal(off_fp)
expect(extras()).to_equal(off_extras)
expect(strs()).to_equal(off_strs)
```

</details>

#### keeps the switch off for no rules and an empty override, and lets the env override a rule

- Apply an empty rule set, then a rule overridden from the environment
   - Expected: expr_attr_apply_sdn("", "cfg.sdn", "").is_ok() is true
   - Expected: expr_attr_extra_placement() equals `direct`
   - Expected: expr_attr_extra_present() equals `-1)  # oracle: -1 means no store was built (switch off`
   - Expected: expr_attr_apply_sdn(SDN_EXTRA_HASH, "cfg.sdn", "extra=column").is_ok() is true
   - Expected: expr_attr_extra_placement() equals `column`
   - Expected: expr_attr_apply_sdn(SDN_EXTRA_HASH, "cfg.sdn", "extra=direct").is_ok() is true
   - Expected: expr_attr_extra_placement() equals `direct`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SDN-02 REQ-010 REQ-012
step("Apply an empty rule set, then a rule overridden from the environment")
expect(expr_attr_apply_sdn("", "cfg.sdn", "").is_ok()).to_equal(true)
expect(expr_attr_extra_placement()).to_equal("direct")
expect(expr_attr_extra_present()).to_equal(-1)  # oracle: -1 means no store was built (switch off)
expect(expr_attr_apply_sdn(SDN_EXTRA_HASH, "cfg.sdn", "extra=column").is_ok()).to_equal(true)
expect(expr_attr_extra_placement()).to_equal("column")
expect(expr_attr_apply_sdn(SDN_EXTRA_HASH, "cfg.sdn", "extra=direct").is_ok()).to_equal(true)
expect(expr_attr_extra_placement()).to_equal("direct")
```

</details>

#### rejects a rule naming an unknown layout and keeps the switch off

- Apply a rule that names an unknown layout
   - Expected: expr_attr_apply_sdn(SDN_EXTRA_BOGUS, "cfg.sdn", "").is_err() is true
   - Expected: expr_attr_extra_placement() equals `direct`
   - Expected: expr_attr_extra_present() equals `-1)  # oracle: -1 means no store was built (switch off`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SDN-03 REQ-010
step("Apply a rule that names an unknown layout")
expect(expr_attr_apply_sdn(SDN_EXTRA_BOGUS, "cfg.sdn", "").is_err()).to_equal(true)
expect(expr_attr_extra_placement()).to_equal("direct")
expect(expr_attr_extra_present()).to_equal(-1)  # oracle: -1 means no store was built (switch off)
```

</details>

#### reads the rule file named by SIMPLE_NODE_ATTR_SDN at expr_reset

- Write a rule file, name it in SIMPLE_NODE_ATTR_SDN and parse
   - Expected: file_write(RULE_PATH, SDN_SVAL_COLUMN) is true
   - Expected: expr_attr_s_val_placement() equals `column`
   - Expected: parse_fingerprint() equals `off_fp`
   - Expected: expr_attr_s_val_placement() equals `direct`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-SDN-01 REQ-010
step("Write a rule file, name it in SIMPLE_NODE_ATTR_SDN and parse")
val off_fp = parse_fixed_with("")
expect(file_write(RULE_PATH, SDN_SVAL_COLUMN)).to_equal(true)
env_set("SIMPLE_NODE_ATTR_SDN", RULE_PATH)
env_set("SIMPLE_NODE_ATTR", "")
parse_fixed_input()
expect(expr_attr_s_val_placement()).to_equal("column")
expect(parse_fingerprint()).to_equal(off_fp)
env_set("SIMPLE_NODE_ATTR_SDN", "")
parse_fixed_input()
expect(expr_attr_s_val_placement()).to_equal("direct")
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

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-010`
- `REQ-012)`
- `REQ-006`
- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `392d89b64ff0ad5e51ec1e81d001045e27327080079075ee73b4717ebcf3fb3c`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `392d89b64ff0ad5e51ec1e81d001045e27327080079075ee73b4717ebcf3fb3c`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `392d89b64ff0ad5e51ec1e81d001045e27327080079075ee73b4717ebcf3fb3c`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 02_integration/compiler/data/ast_attr_apply_sdn_spec.spl
mirror: doc/06_spec/02_integration/compiler/data/ast_attr_apply_sdn_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
02_integration/compiler/data/ast_attr_apply_sdn_spec.spl:58:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'answers identical text and presence on column and sparse hash and switches back' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/data/ast_attr_apply_sdn_spec.spl:69:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'applies extra and s_val together with the same fingerprint' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/data/ast_attr_apply_sdn_spec.spl:83:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'places extra and s_val from site rules with the same parse as off' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/02_integration/compiler/data/ast_attr_apply_sdn_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
