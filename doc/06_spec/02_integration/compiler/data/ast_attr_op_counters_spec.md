# ast_attr_op_counters_spec

> Extends the node-attribute switch of the real compiler AST pool to the `op`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# ast_attr_op_counters_spec

Extends the node-attribute switch of the real compiler AST pool to the `op`

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/data/ast_attr_op_counters_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Extends the node-attribute switch of the real compiler AST pool to the `op`
attribute (the `i_val` slot of BINARY / UNARY / COMPOUND_ASSIGN nodes), adds
opt-in read/write access counters per attribute so placement can be chosen from
measured data, and latches the switch once in the compiler driver (C.2).
Readers are compiler authors and storage owners.
Category: Infrastructure.
## Operator workflow
bin/simple test test/02_integration/compiler/data/ast_attr_op_counters_spec.spl
## Compatibility and limitations
Interpreter lane. Default off builds no store and counts nothing.
## Verification guidance and troubleshooting
A fingerprint mismatch between off and on means a store changed a parse result.
## Lifecycle links
Research: doc/01_research/local/node_attributes.md
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
Architecture: doc/04_architecture/compiler/node_attributes.md
Design: doc/05_design/compiler/node_attributes.md
Requirements: doc/02_requirements/feature/node_attributes.md (REQ-006, REQ-009, REQ-010, REQ-011, REQ-012)

## Scenarios

### op applied to the real AST

#### keeps the parse at the pinned shape when op is off

- Parse the fixed input with no attribute config
   - Expected: parse_shape_fingerprint() equals `AST_ATTR_BASELINE_SHAPE_FINGERPRINT`
   - Expected: expr_attr_op_placement() equals `direct`
   - Expected: expr_attr_op_present() equals `-1)  # oracle: -1 means no store was built (switch off`
- Parse again with op explicitly direct and compare raw fingerprints
   - Expected: parse_with("op=direct") equals `off_fp`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-OP-01 REQ-011 REQ-012
step("Parse the fixed input with no attribute config")
val off_fp = parse_with("")
expect(parse_shape_fingerprint()).to_equal(AST_ATTR_BASELINE_SHAPE_FINGERPRINT)
expect(expr_attr_op_placement()).to_equal("direct")
expect(expr_attr_op_present()).to_equal(-1)  # oracle: -1 means no store was built (switch off)
step("Parse again with op explicitly direct and compare raw fingerprints")
expect(parse_with("op=direct")).to_equal(off_fp)
```

</details>

#### answers identical op values and presence on the sparse hash and the column

- Parse the fixed input with op off and record its op values
   - Expected: off_ops > 0 is true
- Parse with op on the sparse hash, the column, direct and the sparse hash again
   - Expected: parse_with(cfg) equals `off_fp`
   - Expected: ints() equals `off_ints`
   - Expected: expr_attr_op_present() equals `off_ops`
   - Expected: expr_attr_op_placement() equals `sparse_hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-OP-02 REQ-006
step("Parse the fixed input with op off and record its op values")
val off_fp = parse_with("")
val off_ints = ints()
val off_ops = op_nodes()
expect(off_ops > 0).to_equal(true)
step("Parse with op on the sparse hash, the column, direct and the sparse hash again")
for cfg in ["op=sparse_hash", "op=column", "op=direct", "op=sparse_hash"]:
    expect(parse_with(cfg)).to_equal(off_fp)
    expect(ints()).to_equal(off_ints)
    if cfg != "op=direct":
        expect(expr_attr_op_present()).to_equal(off_ops)
expect(expr_attr_op_placement()).to_equal("sparse_hash")
```

</details>

#### keeps op values across a store state take and install while op is on

- Take the op store state and install it again
   - Expected: fp equals `off_fp`
   - Expected: ints() equals `before`
   - Expected: parse_fingerprint() equals `off_fp`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-OP-03 REQ-006
val off_fp = parse_with("")
step("Take the op store state and install it again")
val fp = parse_with("op=sparse_hash,extra=sparse_hash,s_val=column")
expect(fp).to_equal(off_fp)
val before = ints()
val s = expr_store_state_take()
expr_store_state_install(s)
expect(ints()).to_equal(before)
expect(parse_fingerprint()).to_equal(off_fp)
parse_with("")
```

</details>

### node attribute access counters

#### counts nothing and reports an empty summary when counting is off

- Parse with counting off and read the summary
   - Expected: expr_attr_access_counts("op") equals `[-1, -1]`
   - Expected: expr_attr_access_summary() equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-CNT-01 REQ-009 REQ-012
step("Parse with counting off and read the summary")
env_set("SIMPLE_NODE_ATTR_COUNT", "")
parse_with("")
expect(expr_attr_access_counts("op")).to_equal([-1, -1])
expect(expr_attr_access_summary()).to_equal("")
```

</details>

#### counts reads and writes per attribute without changing the parse

- Parse with counting on and read the per-attribute counters
   - Expected: parse_with("") equals `off_fp`
   - Expected: op_before[1] >= op_nodes() is true
   - Expected: ex_before[1] > 0 is true
   - Expected: expr_attr_access_counts("s_val")[1] > 0 is true
   - Expected: op_after[0] - op_before[0] equals `op_nodes()`
   - Expected: expr_attr_access_counts("extra")[0] - ex_before[0] equals `expr_count()`
   - Expected: expr_attr_access_summary() contains `op reads=`
   - Expected: expr_attr_access_counts("op") equals `[-1, -1]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-CNT-02 REQ-009
step("Parse with counting on and read the per-attribute counters")
val off_fp = parse_with("")
env_set("SIMPLE_NODE_ATTR_COUNT", "1")
expect(parse_with("")).to_equal(off_fp)
val op_before = expr_attr_access_counts("op")
val ex_before = expr_attr_access_counts("extra")
expect(op_before[1] >= op_nodes()).to_equal(true)
expect(ex_before[1] > 0).to_equal(true)
expect(expr_attr_access_counts("s_val")[1] > 0).to_equal(true)
parse_fingerprint()
val op_after = expr_attr_access_counts("op")
expect(op_after[0] - op_before[0]).to_equal(op_nodes())
expect(expr_attr_access_counts("extra")[0] - ex_before[0]).to_equal(expr_count())
expect(expr_attr_access_summary().contains("op reads=")).to_equal(true)
env_set("SIMPLE_NODE_ATTR_COUNT", "")
parse_with("")
expect(expr_attr_access_counts("op")).to_equal([-1, -1])
```

</details>

### driver adoption of the node attribute switch

#### latches SIMPLE_NODE_ATTR once when the driver is created

- Create two drivers under different SIMPLE_NODE_ATTR values
   - Expected: d.identity_id > 0 is true
   - Expected: expr_attr_op_placement() equals `sparse_hash`
   - Expected: parse_fingerprint() equals `off_fp`
   - Expected: expr_attr_op_placement() equals `direct`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-DRV-01 REQ-010
step("Create two drivers under different SIMPLE_NODE_ATTR values")
val off_fp = parse_with("")
env_set("SIMPLE_NODE_ATTR", "op=sparse_hash")
val d = CompilerDriver.create(CompileOptions.default())
expect(d.identity_id > 0).to_equal(true)
env_set("SIMPLE_NODE_ATTR", "op=column")
CompilerDriver.create(CompileOptions.default())
env_set("SIMPLE_NODE_ATTR", "")
parse_fixed_input()
expect(expr_attr_op_placement()).to_equal("sparse_hash")
expect(parse_fingerprint()).to_equal(off_fp)
expr_attr_latch_clear()
parse_with("")
expect(expr_attr_op_placement()).to_equal("direct")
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

- `REQ-009`
- `REQ-010`
- `REQ-011`
- `REQ-012)`
- `REQ-006`
- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `91db71dacde6a2678a3f4df9b9ee1bd7a1f31299ac8e788e075e79bd9de30f98`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `91db71dacde6a2678a3f4df9b9ee1bd7a1f31299ac8e788e075e79bd9de30f98`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `91db71dacde6a2678a3f4df9b9ee1bd7a1f31299ac8e788e075e79bd9de30f98`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 02_integration/compiler/data/ast_attr_op_counters_spec.spl
mirror: doc/06_spec/02_integration/compiler/data/ast_attr_op_counters_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
02_integration/compiler/data/ast_attr_op_counters_spec.spl:54:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps the parse at the pinned shape when op is off' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/data/ast_attr_op_counters_spec.spl:64:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'answers identical op values and presence on the sparse hash and the column' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/data/ast_attr_op_counters_spec.spl:79:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps op values across a store state take and install while op is on' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/02_integration/compiler/data/ast_attr_op_counters_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
