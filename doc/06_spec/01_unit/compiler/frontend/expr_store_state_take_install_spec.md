# expr_store_state_take_install_spec

> Executable spec of the expression-store snapshot used by the parser context

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# expr_store_state_take_install_spec

Executable spec of the expression-store snapshot used by the parser context

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/frontend/expr_store_state_take_install_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the expression-store snapshot used by the parser context
for the frontend maintainers who own the flat expression arena in
`src/compiler/10.frontend/core/_AstExpr/nodes.spl`. `expr_store_state_take()`
detaches the expression columns (tag, string values, extra payload) and leaves
fresh detached stores behind; `expr_store_state_install()` re-attaches a
snapshot. The attribute placement modes `direct`, `column` and `sparse_hash`
for the `extra` and `s_val` columns must all honour that contract, so two
interleaved snapshots never read each other's values.

## Operator workflow
Run: `simple test test/01_unit/compiler/frontend/expr_store_state_take_install_spec.spl`
from the repository root. The second scenario resets the expression store and
reconfigures the placement attribute through `expr_attr_apply_config`; it
restores the configured test environment with `expr_reset()` at the end.

## Compatibility and limitations
The spec drives the real expression constructors (`expr_string_lit`,
`expr_if_expr`, `expr_int_lit`) and accessors, so it pins observable node
values, not the private column layout. Placement modes other than the three
listed here are not exercised. Regression reference:
`node_attr_expr_take_reuses_detached_values_2026_11_14`.

## Verification guidance and troubleshooting
A failure on the empty-store expectation means `take` left old columns
attached. A failure after the outer snapshot is re-installed means `install`
did not restore the saved values for that mode. A failure on the fresh node
ids means take did not start a clean owner (fresh nodes must reuse ids 0 and 1
with empty values). The failing placement name appears in the loop variable of
the failing expectation.

## Scenarios

### ExprStoreState ParseContext snapshot (stage 1)

#### take leaves fresh stores and install restores the snapshot

- Take the live expression store and take again to observe the fresh store left behind
   - Expected: fresh.expr_tag.len() equals `0)  # oracle: take leaves empty stores, so the fresh snapshot holds zero expr... (full value in folded executable source)`
- Install the first snapshot and compare its tag count after another take
   - Expected: again.expr_tag.len() equals `a.expr_tag.len()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Take the live expression store and take again to observe the fresh store left behind")
val a = expr_store_state_take()
val fresh = expr_store_state_take()
expect(fresh.expr_tag.len()).to_equal(0)  # oracle: take leaves empty stores, so the fresh snapshot holds zero expression tags
step("Install the first snapshot and compare its tag count after another take")
expr_store_state_install(a)
val again = expr_store_state_take()
expect(again.expr_tag.len()).to_equal(a.expr_tag.len())
expr_store_state_install(again)
```

</details>

#### starts empty detached stores after take and preserves both interleaved snapshots

- Configure the placement mode and build an outer string node and if node
   - Expected: expr_attr_apply_config("extra={placement},s_val={placement}").is_ok() is true
- Take the outer snapshot and confirm it carries the outer values and placement
   - Expected: outer.expr_s_val[old_text] equals `outer`
   - Expected: outer.expr_extra[old_if] equals `37)  # oracle: expr_if_expr stores 37 in the extra payload of the outer if node`
   - Expected: expr_attr_extra_placement() equals `placement`
   - Expected: expr_attr_s_val_placement() equals `placement`
   - Expected: expr_attr_extra_present() equals `0)  # oracle: a detached non-direct store has no present extra rows`
   - Expected: expr_attr_s_val_present() equals `0)  # oracle: a detached non-direct store has no present string rows`
- Build fresh nodes without a reset and confirm they reuse the old ids with empty values
   - Expected: fresh_zero equals `old_text`
   - Expected: fresh_one equals `old_if`
   - Expected: expr_get_str(fresh_zero) equals ``
   - Expected: expr_get_extra(fresh_one) equals `-1)  # oracle: an int literal has no extra payload, which reads back as the -... (full value in folded executable source)`
- Install the outer snapshot and then the inner one and read each value back
   - Expected: expr_get_str(old_text) equals `outer`
   - Expected: expr_get_extra(old_if) equals `37)  # oracle: the outer snapshot restores the 37 stored by the outer if node`
   - Expected: expr_get_str(fresh_zero) equals ``
   - Expected: expr_get_extra(fresh_one) equals `-1)  # oracle: the inner snapshot keeps the int literal's -1 no-extra sentinel`
   - Expected: expr_get_str(inner_text) equals `inner`
   - Expected: expr_get_extra(inner_if) equals `73)  # oracle: expr_if_expr stored 73 in the extra payload of the inner if node`


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# bug=node_attr_expr_take_reuses_detached_values_2026_11_14
# @req REQ-PSC-003
for placement in ["direct", "column", "sparse_hash"]:
    step("Configure the placement mode and build an outer string node and if node")
    expr_reset()
    expect(expr_attr_apply_config("extra={placement},s_val={placement}").is_ok()).to_equal(true)
    val old_text = expr_string_lit("outer", 0)
    val old_if = expr_if_expr(0, 0, 37, 0)
    step("Take the outer snapshot and confirm it carries the outer values and placement")
    val outer = expr_store_state_take()
    expect(outer.expr_s_val[old_text]).to_equal("outer")
    expect(outer.expr_extra[old_if]).to_equal(37)  # oracle: expr_if_expr stores 37 in the extra payload of the outer if node
    expect(expr_attr_extra_placement()).to_equal(placement)
    expect(expr_attr_s_val_placement()).to_equal(placement)
    if placement != "direct":
        expect(expr_attr_extra_present()).to_equal(0)  # oracle: a detached non-direct store has no present extra rows
        expect(expr_attr_s_val_present()).to_equal(0)  # oracle: a detached non-direct store has no present string rows
    # No expr_reset: take itself must have installed fresh owners.
    step("Build fresh nodes without a reset and confirm they reuse the old ids with empty values")
    val fresh_zero = expr_int_lit(9, 0)
    val fresh_one = expr_int_lit(10, 0)
    expect(fresh_zero).to_equal(old_text)
    expect(fresh_one).to_equal(old_if)
    expect(expr_get_str(fresh_zero)).to_equal("")
    expect(expr_get_extra(fresh_one)).to_equal(-1)  # oracle: an int literal has no extra payload, which reads back as the -1 sentinel
    val inner_text = expr_string_lit("inner", 0)
    val inner_if = expr_if_expr(0, 0, 73, 0)
    val inner = expr_store_state_take()
    step("Install the outer snapshot and then the inner one and read each value back")
    expr_store_state_install(outer)
    expect(expr_get_str(old_text)).to_equal("outer")
    expect(expr_get_extra(old_if)).to_equal(37)  # oracle: the outer snapshot restores the 37 stored by the outer if node
    expr_store_state_install(inner)
    expect(expr_get_str(fresh_zero)).to_equal("")
    expect(expr_get_extra(fresh_one)).to_equal(-1)  # oracle: the inner snapshot keeps the int literal's -1 no-extra sentinel
    expect(expr_get_str(inner_text)).to_equal("inner")
    expect(expr_get_extra(inner_if)).to_equal(73)  # oracle: expr_if_expr stored 73 in the extra payload of the inner if node
# Restore the configured test environment after exercising all modes.
expr_reset()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `e46fb57ebf72bab330c2888c6a94bfde1a3ec3eaf777742f8e6b067019944841`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e46fb57ebf72bab330c2888c6a94bfde1a3ec3eaf777742f8e6b067019944841`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e46fb57ebf72bab330c2888c6a94bfde1a3ec3eaf777742f8e6b067019944841`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/frontend/expr_store_state_take_install_spec.spl
mirror: doc/06_spec/01_unit/compiler/frontend/expr_store_state_take_install_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=80 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/frontend/expr_store_state_take_install_spec.spl:48:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'take leaves fresh stores and install restores the snapshot' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/frontend/expr_store_state_take_install_spec.spl:60:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'starts empty detached stores after take and preserves both interleaved snapshots' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/frontend/expr_store_state_take_install_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
