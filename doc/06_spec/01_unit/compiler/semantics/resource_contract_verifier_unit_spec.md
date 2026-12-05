# resource_contract_verifier_unit_spec

> Unit specification of the pure helpers and the three-valued decision procedure

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 16 | 16 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# resource_contract_verifier_unit_spec

Unit specification of the pure helpers and the three-valued decision procedure

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/resource_contract_verifier_unit_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Unit specification of the pure helpers and the three-valued decision procedure
in `resource_contract_verifier_v1.spl`, for the owners of the static cost
analysis who must keep "unproved" from ever being reported as "violated".
The helpers (degree, log power, constant folding, rendering, class labels,
regime lattices, severity) are pinned one expression shape at a time; the
verifier is then driven through every guard that separates Refuted, Verified
and Unproved.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/resource_contract_verifier_unit_spec.spl`.
Complements `resource_contract_and_baseline_spec.spl`, which tells the
end-to-end story; this file pins each branch so a failure names the guard.

## Compatibility and limitations
Expressions and evidence are hand-built; no HIR is analysed. Rule codes are
PERF-CONTRACT-001 (refuted) and PERF-CONTRACT-002 (unproved).

## Verification guidance and troubleshooting
A helper scenario failing means a cost-class computation changed. A verdict
scenario failing names the evidence field (origin, status, relation, regime,
resource) whose guard stopped or started blocking a verdict.

## Scenarios

### cost expression shape helpers

#### detects an unknown term anywhere in an expression tree

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Ask each expression shape whether it contains an unknown term
   - Expected: cost_expr_has_unknown_v1(rv_c(3)) is false
   - Expected: cost_expr_has_unknown_v1(rv_n()) is false
   - Expected: cost_expr_has_unknown_v1(rv_unknown()) is true
   - Expected: cost_expr_has_unknown_v1(rv_add([rv_n(), rv_unknown()])) is true
   - Expected: cost_expr_has_unknown_v1(rv_add([rv_n(), rv_c(1)])) is false
   - Expected: cost_expr_has_unknown_v1(rv_mul([rv_n(), rv_unknown()])) is true
   - Expected: cost_expr_has_unknown_v1(rv_mul([rv_n(), rv_m()])) is false
   - Expected: cost_expr_has_unknown_v1(rv_max([rv_n(), rv_unknown()])) is true
   - Expected: cost_expr_has_unknown_v1(rv_max([rv_n()])) is false
   - Expected: cost_expr_has_unknown_v1(rv_log(rv_unknown())) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.TriangularSum(outer: rv_unknown())) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.AggregateSize(group_count: rv_n(), total_elements: rv_unknown())) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.AggregateSize(group_count: rv_unknown(), total_elements: rv_n())) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.AggregateSize(group_count: rv_n(), total_elements: rv_m())) is false
   - Expected: cost_expr_has_unknown_v1(CostExprV1.KnownCalleeCost(callee_id: "g", substituted: rv_unknown())) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_unknown(), body_cost: rv_n())) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_n(), body_cost: rv_unknown())) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_n(), body_cost: rv_c(1))) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Ask each expression shape whether it contains an unknown term")
expect(cost_expr_has_unknown_v1(rv_c(3))).to_equal(false)
expect(cost_expr_has_unknown_v1(rv_n())).to_equal(false)
expect(cost_expr_has_unknown_v1(rv_unknown())).to_equal(true)
expect(cost_expr_has_unknown_v1(rv_add([rv_n(), rv_unknown()]))).to_equal(true)  # oracle: an unknown addend poisons the sum
expect(cost_expr_has_unknown_v1(rv_add([rv_n(), rv_c(1)]))).to_equal(false)
expect(cost_expr_has_unknown_v1(rv_mul([rv_n(), rv_unknown()]))).to_equal(true)  # oracle: an unknown factor poisons the product
expect(cost_expr_has_unknown_v1(rv_mul([rv_n(), rv_m()]))).to_equal(false)
expect(cost_expr_has_unknown_v1(rv_max([rv_n(), rv_unknown()]))).to_equal(true)  # oracle: an unknown branch poisons the maximum
expect(cost_expr_has_unknown_v1(rv_max([rv_n()]))).to_equal(false)
expect(cost_expr_has_unknown_v1(rv_log(rv_unknown()))).to_equal(true)
expect(cost_expr_has_unknown_v1(CostExprV1.TriangularSum(outer: rv_unknown()))).to_equal(true)
expect(cost_expr_has_unknown_v1(CostExprV1.AggregateSize(group_count: rv_n(), total_elements: rv_unknown()))).to_equal(true)  # oracle: either aggregate side can be unknown
expect(cost_expr_has_unknown_v1(CostExprV1.AggregateSize(group_count: rv_unknown(), total_elements: rv_n()))).to_equal(true)
expect(cost_expr_has_unknown_v1(CostExprV1.AggregateSize(group_count: rv_n(), total_elements: rv_m()))).to_equal(false)
expect(cost_expr_has_unknown_v1(CostExprV1.KnownCalleeCost(callee_id: "g", substituted: rv_unknown()))).to_equal(true)
expect(cost_expr_has_unknown_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_unknown(), body_cost: rv_n()))).to_equal(true)
expect(cost_expr_has_unknown_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_n(), body_cost: rv_unknown()))).to_equal(true)
expect(cost_expr_has_unknown_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_n(), body_cost: rv_c(1)))).to_equal(false)
```

</details>

#### computes the polynomial degree of every expression shape

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Compute degree for leaves, sums, products and wrappers
   - Expected: cost_expr_degree_v1(rv_c(9)) equals `0)  # oracle: a constant has degree zero`
   - Expected: cost_expr_degree_v1(rv_n()) equals `1)  # oracle: one size parameter is degree one`
   - Expected: cost_expr_degree_v1(rv_add([rv_n(), rv_mul([rv_n(), rv_m()])])) equals `2)  # oracle: a sum takes the larger term, n*m is degree 2`
   - Expected: cost_expr_degree_v1(rv_add([rv_mul([rv_n(), rv_m()]), rv_n()])) equals `2)  # oracle: term order does not change the maximum`
   - Expected: cost_expr_degree_v1(rv_mul([rv_n(), rv_n(), rv_n()])) equals `3)  # oracle: degrees add under multiplication`
   - Expected: cost_expr_degree_v1(rv_max([rv_c(1), rv_mul([rv_n(), rv_n()]), rv_n()])) equals `2)  # oracle: a maximum takes the highest branch degree`
   - Expected: cost_expr_degree_v1(rv_max([rv_mul([rv_n(), rv_n()]), rv_n()])) equals `2)  # oracle: the n*n branch is degree two whichever branch comes first`
   - Expected: cost_expr_degree_v1(rv_log(rv_n())) equals `0)  # oracle: a logarithm is below any polynomial degree`
   - Expected: cost_expr_degree_v1(CostExprV1.TriangularSum(outer: rv_n())) equals `2)  # oracle: sum of 1..n is quadratic`
   - Expected: cost_expr_degree_v1(CostExprV1.TriangularSum(outer: rv_c(5))) equals `0)  # oracle: a constant outer bound stays constant`
   - Expected: cost_expr_degree_v1(CostExprV1.AggregateSize(group_count: rv_n(), total_elements: rv_mul([rv_n(), rv_m()]))) equals `2)  # oracle: aggregate takes the larger of its two sides`
   - Expected: cost_expr_degree_v1(CostExprV1.AggregateSize(group_count: rv_mul([rv_n(), rv_m()]), total_elements: rv_n())) equals `2)  # oracle: the larger side is the group count here, degree two`
   - Expected: cost_expr_degree_v1(CostExprV1.KnownCalleeCost(callee_id: "g", substituted: rv_n())) equals `1)  # oracle: a known callee costs what its substituted expression costs`
   - Expected: cost_expr_degree_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_n(), body_cost: rv_n())) equals `2)  # oracle: invocations times body cost multiplies degrees`
   - Expected: cost_expr_degree_v1(rv_unknown()) equals `0)  # oracle: an unknown term contributes no degree`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Compute degree for leaves, sums, products and wrappers")
expect(cost_expr_degree_v1(rv_c(9))).to_equal(0)  # oracle: a constant has degree zero
expect(cost_expr_degree_v1(rv_n())).to_equal(1)  # oracle: one size parameter is degree one
expect(cost_expr_degree_v1(rv_add([rv_n(), rv_mul([rv_n(), rv_m()])]))).to_equal(2)  # oracle: a sum takes the larger term, n*m is degree 2
expect(cost_expr_degree_v1(rv_add([rv_mul([rv_n(), rv_m()]), rv_n()]))).to_equal(2)  # oracle: term order does not change the maximum
expect(cost_expr_degree_v1(rv_mul([rv_n(), rv_n(), rv_n()]))).to_equal(3)  # oracle: degrees add under multiplication
expect(cost_expr_degree_v1(rv_max([rv_c(1), rv_mul([rv_n(), rv_n()]), rv_n()]))).to_equal(2)  # oracle: a maximum takes the highest branch degree
expect(cost_expr_degree_v1(rv_max([rv_mul([rv_n(), rv_n()]), rv_n()]))).to_equal(2)  # oracle: the n*n branch is degree two whichever branch comes first
expect(cost_expr_degree_v1(rv_log(rv_n()))).to_equal(0)  # oracle: a logarithm is below any polynomial degree
expect(cost_expr_degree_v1(CostExprV1.TriangularSum(outer: rv_n()))).to_equal(2)  # oracle: sum of 1..n is quadratic
expect(cost_expr_degree_v1(CostExprV1.TriangularSum(outer: rv_c(5)))).to_equal(0)  # oracle: a constant outer bound stays constant
expect(cost_expr_degree_v1(CostExprV1.AggregateSize(group_count: rv_n(), total_elements: rv_mul([rv_n(), rv_m()])))).to_equal(2)  # oracle: aggregate takes the larger of its two sides
expect(cost_expr_degree_v1(CostExprV1.AggregateSize(group_count: rv_mul([rv_n(), rv_m()]), total_elements: rv_n()))).to_equal(2)  # oracle: the larger side is the group count here, degree two
expect(cost_expr_degree_v1(CostExprV1.KnownCalleeCost(callee_id: "g", substituted: rv_n()))).to_equal(1)  # oracle: a known callee costs what its substituted expression costs
expect(cost_expr_degree_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_n(), body_cost: rv_n()))).to_equal(2)  # oracle: invocations times body cost multiplies degrees
expect(cost_expr_degree_v1(rv_unknown())).to_equal(0)  # oracle: an unknown term contributes no degree
```

</details>

#### computes the logarithm power of every expression shape

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Compute log power for leaves, wrappers and combinations
   - Expected: cost_expr_log_power_v1(rv_c(2)) equals `0)  # oracle: constants carry no log factor`
   - Expected: cost_expr_log_power_v1(rv_n()) equals `0)  # oracle: a bare size carries no log factor`
   - Expected: cost_expr_log_power_v1(rv_log(rv_n())) equals `1)  # oracle: log of a size is one log factor`
   - Expected: cost_expr_log_power_v1(rv_log(rv_log(rv_c(2)))) equals `0)  # oracle: log of a constant adds no factor`
   - Expected: cost_expr_log_power_v1(rv_log(rv_log(rv_n()))) equals `1)  # oracle: the inner log has degree 0 but log power 1, so the outer still ... (full value in folded executable source)`
   - Expected: cost_expr_log_power_v1(rv_mul([rv_n(), rv_log(rv_n())])) equals `1)  # oracle: n log n has one log factor`
   - Expected: cost_expr_log_power_v1(rv_mul([rv_log(rv_n()), rv_log(rv_m())])) equals `2)  # oracle: log powers add under multiplication`
- Compute log power of sums and maxima, which only count the leading degree
   - Expected: cost_expr_log_power_v1(rv_add([rv_n(), leading_log])) equals `1)  # oracle: both terms have degree 1; the one with a log wins`
   - Expected: cost_expr_log_power_v1(rv_add([leading_log, rv_n()])) equals `1)  # oracle: a later term with a lower log does not lower the result`
   - Expected: cost_expr_log_power_v1(rv_add([rv_log(rv_n()), rv_mul([rv_n(), rv_n()])])) equals `0)  # oracle: the log term is below the leading degree 2 term`
   - Expected: cost_expr_log_power_v1(rv_max([rv_n(), leading_log])) equals `1)  # oracle: the n log n branch ties on degree and brings one log factor`
   - Expected: cost_expr_log_power_v1(rv_max([leading_log, rv_n()])) equals `1)  # oracle: branch order does not matter`
   - Expected: cost_expr_log_power_v1(rv_max([rv_log(rv_n()), rv_mul([rv_n(), rv_n()])])) equals `0)  # oracle: the log-only branch has lower degree than n*n so only n*n count... (full value in folded executable source)`
- Compute log power of triangular, aggregate, callee, callback and unknown terms
   - Expected: cost_expr_log_power_v1(CostExprV1.TriangularSum(outer: rv_log(rv_n()))) equals `2)  # oracle: the triangular sum doubles the outer log power`
   - Expected: cost_expr_log_power_v1(CostExprV1.AggregateSize(group_count: rv_log(rv_n()), total_elements: rv_n())) equals `1)  # oracle: the group-count side carries the single log factor`
   - Expected: cost_expr_log_power_v1(CostExprV1.AggregateSize(group_count: rv_n(), total_elements: rv_log(rv_n()))) equals `1)  # oracle: aggregate takes the larger log power of its sides`
   - Expected: cost_expr_log_power_v1(CostExprV1.KnownCalleeCost(callee_id: "g", substituted: rv_log(rv_n()))) equals `1)  # oracle: a known callee carries its substituted log power`
   - Expected: cost_expr_log_power_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_log(rv_n()), body_cost: rv_log(rv_m()))) equals `2)  # oracle: invocations and body each carry one log factor, and powers add`
   - Expected: cost_expr_log_power_v1(rv_unknown()) equals `0)  # oracle: an unknown term contributes no log factor`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Compute log power for leaves, wrappers and combinations")
expect(cost_expr_log_power_v1(rv_c(2))).to_equal(0)  # oracle: constants carry no log factor
expect(cost_expr_log_power_v1(rv_n())).to_equal(0)  # oracle: a bare size carries no log factor
expect(cost_expr_log_power_v1(rv_log(rv_n()))).to_equal(1)  # oracle: log of a size is one log factor
expect(cost_expr_log_power_v1(rv_log(rv_log(rv_c(2))))).to_equal(0)  # oracle: log of a constant adds no factor
expect(cost_expr_log_power_v1(rv_log(rv_log(rv_n())))).to_equal(1)  # oracle: the inner log has degree 0 but log power 1, so the outer still counts one
expect(cost_expr_log_power_v1(rv_mul([rv_n(), rv_log(rv_n())]))).to_equal(1)  # oracle: n log n has one log factor
expect(cost_expr_log_power_v1(rv_mul([rv_log(rv_n()), rv_log(rv_m())]))).to_equal(2)  # oracle: log powers add under multiplication
step("Compute log power of sums and maxima, which only count the leading degree")
val leading_log = rv_mul([rv_n(), rv_log(rv_n())])
expect(cost_expr_log_power_v1(rv_add([rv_n(), leading_log]))).to_equal(1)  # oracle: both terms have degree 1; the one with a log wins
expect(cost_expr_log_power_v1(rv_add([leading_log, rv_n()]))).to_equal(1)  # oracle: a later term with a lower log does not lower the result
expect(cost_expr_log_power_v1(rv_add([rv_log(rv_n()), rv_mul([rv_n(), rv_n()])]))).to_equal(0)  # oracle: the log term is below the leading degree 2 term
expect(cost_expr_log_power_v1(rv_max([rv_n(), leading_log]))).to_equal(1)  # oracle: the n log n branch ties on degree and brings one log factor
expect(cost_expr_log_power_v1(rv_max([leading_log, rv_n()]))).to_equal(1)  # oracle: branch order does not matter
expect(cost_expr_log_power_v1(rv_max([rv_log(rv_n()), rv_mul([rv_n(), rv_n()])]))).to_equal(0)  # oracle: the log-only branch has lower degree than n*n so only n*n counts, with no log
step("Compute log power of triangular, aggregate, callee, callback and unknown terms")
expect(cost_expr_log_power_v1(CostExprV1.TriangularSum(outer: rv_log(rv_n())))).to_equal(2)  # oracle: the triangular sum doubles the outer log power
expect(cost_expr_log_power_v1(CostExprV1.AggregateSize(group_count: rv_log(rv_n()), total_elements: rv_n()))).to_equal(1)  # oracle: the group-count side carries the single log factor
expect(cost_expr_log_power_v1(CostExprV1.AggregateSize(group_count: rv_n(), total_elements: rv_log(rv_n())))).to_equal(1)  # oracle: aggregate takes the larger log power of its sides
expect(cost_expr_log_power_v1(CostExprV1.KnownCalleeCost(callee_id: "g", substituted: rv_log(rv_n())))).to_equal(1)  # oracle: a known callee carries its substituted log power
expect(cost_expr_log_power_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_log(rv_n()), body_cost: rv_log(rv_m())))).to_equal(2)  # oracle: invocations and body each carry one log factor, and powers add
expect(cost_expr_log_power_v1(rv_unknown())).to_equal(0)  # oracle: an unknown term contributes no log factor
```

</details>

#### folds constant expressions and refuses anything symbolic

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Fold sums, products and maxima of constants
   - Expected: rv_const(rv_c(7)) equals `7)  # oracle: a constant folds to itself`
   - Expected: rv_const(rv_add([rv_c(2), rv_c(3)])) equals `5)  # oracle: 2 + 3`
   - Expected: rv_const(rv_mul([rv_c(2), rv_c(3), rv_c(4)])) equals `24)  # oracle: 2 * 3 * 4`
   - Expected: rv_const(rv_max([rv_c(2), rv_c(9), rv_c(5)])) equals `9)  # oracle: the largest branch`
   - Expected: rv_const(rv_max([rv_c(9), rv_c(2)])) equals `9)  # oracle: a later smaller branch does not replace the best`
   - Expected: rv_const(rv_max([rv_c(-4), rv_c(-9)])) equals `-4)  # oracle: the first branch seeds the maximum even when negative`
   - Expected: rv_const(rv_max([])) equals `0)  # oracle: an empty maximum folds to zero`
   - Expected: rv_const(CostExprV1.KnownCalleeCost(callee_id: "g", substituted: rv_c(6))) equals `6)  # oracle: a known callee folds to its substituted constant`
- Refuse symbolic operands in every combinator
   - Expected: rv_const(rv_n()) equals `-999)  # oracle: -999 is this spec's sentinel for "does not fold"`
   - Expected: rv_const(rv_add([rv_c(1), rv_n()])) equals `-999)  # oracle: sentinel, a symbolic term blocks folding`
   - Expected: rv_const(rv_mul([rv_c(1), rv_n()])) equals `-999)  # oracle: sentinel, a symbolic factor blocks folding`
   - Expected: rv_const(rv_max([rv_c(1), rv_n()])) equals `-999)  # oracle: sentinel, a symbolic branch blocks folding`
   - Expected: rv_const(rv_log(rv_c(2))) equals `-999)  # oracle: a logarithm is not folded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Fold sums, products and maxima of constants")
expect(rv_const(rv_c(7))).to_equal(7)  # oracle: a constant folds to itself
expect(rv_const(rv_add([rv_c(2), rv_c(3)]))).to_equal(5)  # oracle: 2 + 3
expect(rv_const(rv_mul([rv_c(2), rv_c(3), rv_c(4)]))).to_equal(24)  # oracle: 2 * 3 * 4
expect(rv_const(rv_max([rv_c(2), rv_c(9), rv_c(5)]))).to_equal(9)  # oracle: the largest branch
expect(rv_const(rv_max([rv_c(9), rv_c(2)]))).to_equal(9)  # oracle: a later smaller branch does not replace the best
expect(rv_const(rv_max([rv_c(-4), rv_c(-9)]))).to_equal(-4)  # oracle: the first branch seeds the maximum even when negative
expect(rv_const(rv_max([]))).to_equal(0)  # oracle: an empty maximum folds to zero
expect(rv_const(CostExprV1.KnownCalleeCost(callee_id: "g", substituted: rv_c(6)))).to_equal(6)  # oracle: a known callee folds to its substituted constant
step("Refuse symbolic operands in every combinator")
expect(rv_const(rv_n())).to_equal(-999)  # oracle: -999 is this spec's sentinel for "does not fold"
expect(rv_const(rv_add([rv_c(1), rv_n()]))).to_equal(-999)  # oracle: sentinel, a symbolic term blocks folding
expect(rv_const(rv_mul([rv_c(1), rv_n()]))).to_equal(-999)  # oracle: sentinel, a symbolic factor blocks folding
expect(rv_const(rv_max([rv_c(1), rv_n()]))).to_equal(-999)  # oracle: sentinel, a symbolic branch blocks folding
expect(rv_const(rv_log(rv_c(2)))).to_equal(-999)  # oracle: a logarithm is not folded
```

</details>

#### renders every expression shape deterministically

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Render leaves, combinators and wrappers
   - Expected: render_cost_expr_v1(rv_c(4)) equals `4`
   - Expected: render_cost_expr_v1(rv_n()) equals `length(n)`
   - Expected: render_cost_expr_v1(rv_add([])) equals `"0")  # oracle: an empty sum renders as its identity`
   - Expected: render_cost_expr_v1(rv_add([rv_n(), rv_c(1)])) equals `length(n) + 1`
   - Expected: render_cost_expr_v1(rv_mul([])) equals `"1")  # oracle: an empty product renders as its identity`
   - Expected: render_cost_expr_v1(rv_mul([rv_n(), rv_m()])) equals `length(n) * bytes(m)`
   - Expected: render_cost_expr_v1(rv_max([rv_n(), rv_c(2)])) equals `max(length(n), 2)`
   - Expected: render_cost_expr_v1(rv_log(rv_n())) equals `log(length(n))`
   - Expected: render_cost_expr_v1(CostExprV1.TriangularSum(outer: rv_n())) equals `triangular_sum(length(n))`
   - Expected: render_cost_expr_v1(CostExprV1.AggregateSize(group_count: rv_n(), total_elements: rv_m())) equals `length(n) + bytes(m)`
   - Expected: render_cost_expr_v1(CostExprV1.KnownCalleeCost(callee_id: "g", substituted: rv_n())) equals `g[length(n)]`
   - Expected: render_cost_expr_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_n(), body_cost: rv_c(1))) equals `length(n) * callback(cb: 1)`
   - Expected: render_cost_expr_v1(rv_unknown()) equals `unknown(opaque call)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Render leaves, combinators and wrappers")
expect(render_cost_expr_v1(rv_c(4))).to_equal("4")
expect(render_cost_expr_v1(rv_n())).to_equal("length(n)")
expect(render_cost_expr_v1(rv_add([]))).to_equal("0")  # oracle: an empty sum renders as its identity
expect(render_cost_expr_v1(rv_add([rv_n(), rv_c(1)]))).to_equal("length(n) + 1")
expect(render_cost_expr_v1(rv_mul([]))).to_equal("1")  # oracle: an empty product renders as its identity
expect(render_cost_expr_v1(rv_mul([rv_n(), rv_m()]))).to_equal("length(n) * bytes(m)")
expect(render_cost_expr_v1(rv_max([rv_n(), rv_c(2)]))).to_equal("max(length(n), 2)")
expect(render_cost_expr_v1(rv_log(rv_n()))).to_equal("log(length(n))")
expect(render_cost_expr_v1(CostExprV1.TriangularSum(outer: rv_n()))).to_equal("triangular_sum(length(n))")
expect(render_cost_expr_v1(CostExprV1.AggregateSize(group_count: rv_n(), total_elements: rv_m()))).to_equal("length(n) + bytes(m)")
expect(render_cost_expr_v1(CostExprV1.KnownCalleeCost(callee_id: "g", substituted: rv_n()))).to_equal("g[length(n)]")
expect(render_cost_expr_v1(CostExprV1.CallbackTerm(callback_param: "cb", invocations: rv_n(), body_cost: rv_c(1)))).to_equal("length(n) * callback(cb: 1)")
expect(render_cost_expr_v1(rv_unknown())).to_equal("unknown(opaque call)")
```

</details>

#### labels asymptotic classes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Label each named class and the polynomial fallbacks
   - Expected: asymptotic_class_label_v1(0, 0) equals `constant`
   - Expected: asymptotic_class_label_v1(-1, 0) equals `"constant")  # oracle: a non-positive degree with no log is still constant`
   - Expected: asymptotic_class_label_v1(0, 1) equals `logarithmic`
   - Expected: asymptotic_class_label_v1(1, 0) equals `linear`
   - Expected: asymptotic_class_label_v1(1, 1) equals `linearithmic`
   - Expected: asymptotic_class_label_v1(2, 0) equals `quadratic`
   - Expected: asymptotic_class_label_v1(3, 0) equals `cubic`
   - Expected: asymptotic_class_label_v1(4, 0) equals `"polynomial(degree=4)")  # oracle: degree 4 has no special name`
   - Expected: asymptotic_class_label_v1(2, 1) equals `"polynomial(degree=2,log=1)")  # oracle: quadratic with a log factor is not n... (full value in folded executable source)`
   - Expected: asymptotic_class_label_v1(0, 2) equals `polynomial(degree=0,log=2)`
   - Expected: asymptotic_class_label_v1(1, 2) equals `"polynomial(degree=1,log=2)")  # oracle: linear with two log factors is not a... (full value in folded executable source)`
   - Expected: asymptotic_class_label_v1(3, 1) equals `"polynomial(degree=3,log=1)")  # oracle: cubic with a log factor is not the n... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Label each named class and the polynomial fallbacks")
expect(asymptotic_class_label_v1(0, 0)).to_equal("constant")
expect(asymptotic_class_label_v1(-1, 0)).to_equal("constant")  # oracle: a non-positive degree with no log is still constant
expect(asymptotic_class_label_v1(0, 1)).to_equal("logarithmic")
expect(asymptotic_class_label_v1(1, 0)).to_equal("linear")
expect(asymptotic_class_label_v1(1, 1)).to_equal("linearithmic")
expect(asymptotic_class_label_v1(2, 0)).to_equal("quadratic")
expect(asymptotic_class_label_v1(3, 0)).to_equal("cubic")
expect(asymptotic_class_label_v1(4, 0)).to_equal("polynomial(degree=4)")  # oracle: degree 4 has no special name
expect(asymptotic_class_label_v1(2, 1)).to_equal("polynomial(degree=2,log=1)")  # oracle: quadratic with a log factor is not named
expect(asymptotic_class_label_v1(0, 2)).to_equal("polynomial(degree=0,log=2)")
expect(asymptotic_class_label_v1(1, 2)).to_equal("polynomial(degree=1,log=2)")  # oracle: linear with two log factors is not a named class
expect(asymptotic_class_label_v1(3, 1)).to_equal("polynomial(degree=3,log=1)")  # oracle: cubic with a log factor is not the named cubic
```

</details>

### regime lattices and severity

#### lets stronger regimes satisfy weaker upper-bound requirements only

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Check evidence regimes against each required regime
   - Expected: regime_satisfies_upper_contract_v1(BoundRegime.WorstCase, BoundRegime.WorstCase) is true
   - Expected: regime_satisfies_upper_contract_v1(BoundRegime.Expected, BoundRegime.WorstCase) is false
   - Expected: regime_satisfies_upper_contract_v1(BoundRegime.WorstCase, BoundRegime.Amortized) is true
   - Expected: regime_satisfies_upper_contract_v1(BoundRegime.Amortized, BoundRegime.Amortized) is true
   - Expected: regime_satisfies_upper_contract_v1(BoundRegime.Expected, BoundRegime.Amortized) is false
   - Expected: regime_satisfies_upper_contract_v1(BoundRegime.WorstCase, BoundRegime.Expected) is true
   - Expected: regime_satisfies_upper_contract_v1(BoundRegime.Expected, BoundRegime.Expected) is true
   - Expected: regime_satisfies_upper_contract_v1(BoundRegime.Amortized, BoundRegime.Expected) is false
   - Expected: regime_satisfies_upper_contract_v1(BoundRegime.Amortized, BoundRegime.ExpectedAmortized) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Check evidence regimes against each required regime")
expect(regime_satisfies_upper_contract_v1(BoundRegime.WorstCase, BoundRegime.WorstCase)).to_equal(true)
expect(regime_satisfies_upper_contract_v1(BoundRegime.Expected, BoundRegime.WorstCase)).to_equal(false)  # oracle: an expected bound says nothing about the worst case
expect(regime_satisfies_upper_contract_v1(BoundRegime.WorstCase, BoundRegime.Amortized)).to_equal(true)
expect(regime_satisfies_upper_contract_v1(BoundRegime.Amortized, BoundRegime.Amortized)).to_equal(true)
expect(regime_satisfies_upper_contract_v1(BoundRegime.Expected, BoundRegime.Amortized)).to_equal(false)
expect(regime_satisfies_upper_contract_v1(BoundRegime.WorstCase, BoundRegime.Expected)).to_equal(true)
expect(regime_satisfies_upper_contract_v1(BoundRegime.Expected, BoundRegime.Expected)).to_equal(true)
expect(regime_satisfies_upper_contract_v1(BoundRegime.Amortized, BoundRegime.Expected)).to_equal(false)
expect(regime_satisfies_upper_contract_v1(BoundRegime.Amortized, BoundRegime.ExpectedAmortized)).to_equal(true)  # oracle: the weakest requirement accepts any regime
```

</details>

#### refutes only with a lower bound that holds in the required regime

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Check lower-bound evidence regimes against each required regime
   - Expected: regime_refutes_lower_contract_v1(BoundRegime.Expected, BoundRegime.WorstCase) is true
   - Expected: regime_refutes_lower_contract_v1(BoundRegime.Expected, BoundRegime.Expected) is true
   - Expected: regime_refutes_lower_contract_v1(BoundRegime.ExpectedAmortized, BoundRegime.Expected) is true
   - Expected: regime_refutes_lower_contract_v1(BoundRegime.WorstCase, BoundRegime.Expected) is false
   - Expected: regime_refutes_lower_contract_v1(BoundRegime.Amortized, BoundRegime.Amortized) is true
   - Expected: regime_refutes_lower_contract_v1(BoundRegime.ExpectedAmortized, BoundRegime.Amortized) is true
   - Expected: regime_refutes_lower_contract_v1(BoundRegime.Expected, BoundRegime.Amortized) is false
   - Expected: regime_refutes_lower_contract_v1(BoundRegime.ExpectedAmortized, BoundRegime.ExpectedAmortized) is true
   - Expected: regime_refutes_lower_contract_v1(BoundRegime.WorstCase, BoundRegime.ExpectedAmortized) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Check lower-bound evidence regimes against each required regime")
expect(regime_refutes_lower_contract_v1(BoundRegime.Expected, BoundRegime.WorstCase)).to_equal(true)  # oracle: any lower bound is a worst-case witness
expect(regime_refutes_lower_contract_v1(BoundRegime.Expected, BoundRegime.Expected)).to_equal(true)
expect(regime_refutes_lower_contract_v1(BoundRegime.ExpectedAmortized, BoundRegime.Expected)).to_equal(true)
expect(regime_refutes_lower_contract_v1(BoundRegime.WorstCase, BoundRegime.Expected)).to_equal(false)
expect(regime_refutes_lower_contract_v1(BoundRegime.Amortized, BoundRegime.Amortized)).to_equal(true)
expect(regime_refutes_lower_contract_v1(BoundRegime.ExpectedAmortized, BoundRegime.Amortized)).to_equal(true)
expect(regime_refutes_lower_contract_v1(BoundRegime.Expected, BoundRegime.Amortized)).to_equal(false)
expect(regime_refutes_lower_contract_v1(BoundRegime.ExpectedAmortized, BoundRegime.ExpectedAmortized)).to_equal(true)
expect(regime_refutes_lower_contract_v1(BoundRegime.WorstCase, BoundRegime.ExpectedAmortized)).to_equal(false)
```

</details>

#### maps verdicts to severities, escalating unproved only under strict verification

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Map each verdict
   - Expected: contract_check_severity_v1(base) equals `ok`
   - Expected: contract_check_severity_v1(refuted) equals `error`
   - Expected: contract_check_severity_v1(lax) equals `"warning")  # oracle: unproved is a warning when not strict`
   - Expected: contract_check_severity_v1(strict) equals `"error")  # oracle: strict verification turns unproved into an error`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Map each verdict")
val base = verify_resource_contract_v1(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.UpperBound)], [])
expect(contract_check_severity_v1(base)).to_equal("ok")
val refuted = verify_resource_contract_v1(rv_linear_contract(), [rv_good(rv_mul([rv_n(), rv_n()]), BoundRelation.LowerBound)], [])
expect(contract_check_severity_v1(refuted)).to_equal("error")
val lax = verify_resource_contract_v1(rv_linear_contract(), [], [])
expect(contract_check_severity_v1(lax)).to_equal("warning")  # oracle: unproved is a warning when not strict
val strict = verify_resource_contract_v1(rv_contract(rv_n(), 1, Option.None, BoundRegime.WorstCase, true), [], [])
expect(contract_check_severity_v1(strict)).to_equal("error")  # oracle: strict verification turns unproved into an error
```

</details>

### contract verification: refutation

#### refutes with a measured counter only when every sample guard holds

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Declare a concrete limit of 100 operations and feed samples that each break one guard
   - Expected: rv_verdict(limited, [], [rv_sample(101)]) equals `"Refuted")  # oracle: 101 operations exceed the 100 limit`
   - Expected: rv_verdict(limited, [], [rv_sample(100)]) equals `"Unproved")  # oracle: exactly the limit is not an excess`
   - Expected: rv_verdict(limited, [], [off]) equals `"Unproved")  # oracle: samples count only when opted in`
   - Expected: rv_verdict(limited, [], [heuristic]) equals `"Unproved")  # oracle: only Measured samples may refute`
   - Expected: rv_verdict(limited, [], [other_fn]) equals `"Unproved")  # oracle: a sample of another function is irrelevant`
   - Expected: rv_verdict(limited, [], [other_resource]) equals `"Unproved")  # oracle: a sample of another resource is irrelevant`
- Check the refutation text and a non-worst-case regime that ignores samples
   - Expected: check.rule_code equals `PERF-CONTRACT-001`
   - Expected: rv_verdict(amortized, [], [rv_sample(101)]) equals `"Unproved")  # oracle: one run cannot witness an amortized budget`
- Give no concrete limit at all
   - Expected: rv_verdict(rv_linear_contract(), [], [rv_sample(101)]) equals `"Unproved")  # oracle: without a limit samples have nothing to exceed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Declare a concrete limit of 100 operations and feed samples that each break one guard")
val limited = rv_contract(rv_n(), 1, Option.Some(100), BoundRegime.WorstCase, false)
expect(rv_verdict(limited, [], [rv_sample(101)])).to_equal("Refuted")  # oracle: 101 operations exceed the 100 limit
expect(rv_verdict(limited, [], [rv_sample(100)])).to_equal("Unproved")  # oracle: exactly the limit is not an excess
var off = rv_sample(500)
off.opt_in_enabled = false
expect(rv_verdict(limited, [], [off])).to_equal("Unproved")  # oracle: samples count only when opted in
var heuristic = rv_sample(500)
heuristic.origin = BoundOrigin.Heuristic
expect(rv_verdict(limited, [], [heuristic])).to_equal("Unproved")  # oracle: only Measured samples may refute
var other_fn = rv_sample(500)
other_fn.function_id = "pkg.other"
expect(rv_verdict(limited, [], [other_fn])).to_equal("Unproved")  # oracle: a sample of another function is irrelevant
var other_resource = rv_sample(500)
other_resource.resource = PerfResourceDimension.IoCalls
expect(rv_verdict(limited, [], [other_resource])).to_equal("Unproved")  # oracle: a sample of another resource is irrelevant
step("Check the refutation text and a non-worst-case regime that ignores samples")
val check = verify_resource_contract_v1(limited, [], [rv_sample(101)])
expect(check.rule_code).to_equal("PERF-CONTRACT-001")
expect(check.explanation).to_contain("steps")
expect(check.witness_or_reason).to_contain("workload=big")
val amortized = rv_contract(rv_n(), 1, Option.Some(100), BoundRegime.Amortized, false)
expect(rv_verdict(amortized, [], [rv_sample(101)])).to_equal("Unproved")  # oracle: one run cannot witness an amortized budget
step("Give no concrete limit at all")
expect(rv_verdict(rv_linear_contract(), [], [rv_sample(101)])).to_equal("Unproved")  # oracle: without a limit samples have nothing to exceed
```

</details>

#### refutes with trusted complete lower bounds that exceed the declared class

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Offer a quadratic lower bound against a linear contract, then break one guard at a time
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(quad, BoundRelation.LowerBound)], []) equals `"Refuted")  # oracle: degree 2 exceeds declared degree 1`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(quad, BoundRelation.Exact)], []) equals `Refuted`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(quad, BoundRelation.TightBound)], []) equals `Refuted`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(quad, BoundRelation.UpperBound)], []) equals `"Unproved")  # oracle: an upper bound never witnesses a violation`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(quad, BoundRelation.Estimate)], []) equals `Unproved`
   - Expected: rv_verdict(rv_linear_contract(), [partial], []) equals `"Unproved")  # oracle: incomplete analysis cannot refute`
   - Expected: rv_verdict(rv_linear_contract(), [unknown_inside], []) equals `"Unproved")  # oracle: an unknown term cannot refute`
   - Expected: rv_verdict(rv_linear_contract(), [heuristic], []) equals `"Unproved")  # oracle: heuristic origin is not trusted`
   - Expected: rv_verdict(rv_linear_contract(), [imported], []) equals `"Refuted")  # oracle: an imported contract is a trusted origin`
   - Expected: rv_verdict(expected_contract, [expected_regime], []) equals `"Unproved")  # oracle: a worst-case lower bound does not refute an expected-t... (full value in folded executable source)`
- Refute by log power at equal degree and stay quiet when the bound fits
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(nlogn, BoundRelation.LowerBound)], []) equals `"Refuted")  # oracle: n log n exceeds linear at equal degree`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.LowerBound)], []) equals `"Unproved")  # oracle: a linear lower bound does not exceed a linear contract... (full value in folded executable source)`
- Other resource evidence is ignored
   - Expected: rv_verdict(rv_linear_contract(), [io], []) equals `"Unproved")  # oracle: only Work evidence concerns a Work contract`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Offer a quadratic lower bound against a linear contract, then break one guard at a time")
val quad = rv_mul([rv_n(), rv_n()])
expect(rv_verdict(rv_linear_contract(), [rv_good(quad, BoundRelation.LowerBound)], [])).to_equal("Refuted")  # oracle: degree 2 exceeds declared degree 1
expect(rv_verdict(rv_linear_contract(), [rv_good(quad, BoundRelation.Exact)], [])).to_equal("Refuted")
expect(rv_verdict(rv_linear_contract(), [rv_good(quad, BoundRelation.TightBound)], [])).to_equal("Refuted")
expect(rv_verdict(rv_linear_contract(), [rv_good(quad, BoundRelation.UpperBound)], [])).to_equal("Unproved")  # oracle: an upper bound never witnesses a violation
expect(rv_verdict(rv_linear_contract(), [rv_good(quad, BoundRelation.Estimate)], [])).to_equal("Unproved")
val partial = rv_ev(quad, BoundRelation.LowerBound, BoundRegime.WorstCase, AnalysisResultStatus.Partial, BoundOrigin.Inferred)
expect(rv_verdict(rv_linear_contract(), [partial], [])).to_equal("Unproved")  # oracle: incomplete analysis cannot refute
val unknown_inside = rv_good(rv_add([quad, rv_unknown()]), BoundRelation.LowerBound)
expect(rv_verdict(rv_linear_contract(), [unknown_inside], [])).to_equal("Unproved")  # oracle: an unknown term cannot refute
val heuristic = rv_ev(quad, BoundRelation.LowerBound, BoundRegime.WorstCase, AnalysisResultStatus.Complete, BoundOrigin.Heuristic)
expect(rv_verdict(rv_linear_contract(), [heuristic], [])).to_equal("Unproved")  # oracle: heuristic origin is not trusted
val imported = rv_ev(quad, BoundRelation.LowerBound, BoundRegime.WorstCase, AnalysisResultStatus.Complete, BoundOrigin.ImportedContract)
expect(rv_verdict(rv_linear_contract(), [imported], [])).to_equal("Refuted")  # oracle: an imported contract is a trusted origin
val expected_regime = rv_ev(quad, BoundRelation.LowerBound, BoundRegime.WorstCase, AnalysisResultStatus.Complete, BoundOrigin.Inferred)
val expected_contract = rv_contract(rv_n(), 1, Option.None, BoundRegime.Expected, false)
expect(rv_verdict(expected_contract, [expected_regime], [])).to_equal("Unproved")  # oracle: a worst-case lower bound does not refute an expected-time contract
step("Refute by log power at equal degree and stay quiet when the bound fits")
val nlogn = rv_mul([rv_n(), rv_log(rv_n())])
expect(rv_verdict(rv_linear_contract(), [rv_good(nlogn, BoundRelation.LowerBound)], [])).to_equal("Refuted")  # oracle: n log n exceeds linear at equal degree
expect(rv_verdict(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.LowerBound)], [])).to_equal("Unproved")  # oracle: a linear lower bound does not exceed a linear contract, and a lower bound cannot verify
step("Other resource evidence is ignored")
var io = rv_good(quad, BoundRelation.LowerBound)
io.resource = PerfResourceDimension.IoCalls
expect(rv_verdict(rv_linear_contract(), [io], [])).to_equal("Unproved")  # oracle: only Work evidence concerns a Work contract
```

</details>

#### refutes constants that exceed the concrete limit and shows the expression text

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Offer a constant lower bound of 150 against a limit of 100, 150 and a symbolic bound
   - Expected: over.verdict.name() equals `"Refuted")  # oracle: 150 operations exceed the limit 100`
   - Expected: rv_verdict(at, [rv_good(rv_c(150), BoundRelation.LowerBound)], []) equals `"Unproved")  # oracle: equal to the limit is not an excess`
   - Expected: rv_verdict(limited, [rv_good(rv_n(), BoundRelation.LowerBound)], []) equals `"Unproved")  # oracle: a symbolic bound has no constant to compare`
- Render the expression when the evidence carries no rendered text


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Offer a constant lower bound of 150 against a limit of 100, 150 and a symbolic bound")
val limited = rv_contract(rv_n(), 1, Option.Some(100), BoundRegime.WorstCase, false)
val over = verify_resource_contract_v1(limited, [rv_good(rv_c(150), BoundRelation.Exact)], [])
expect(over.verdict.name()).to_equal("Refuted")  # oracle: 150 operations exceed the limit 100
expect(over.explanation).to_contain("150")
expect(over.witness_or_reason).to_contain("limit=100")
val at = rv_contract(rv_n(), 1, Option.Some(150), BoundRegime.WorstCase, false)
expect(rv_verdict(at, [rv_good(rv_c(150), BoundRelation.LowerBound)], [])).to_equal("Unproved")  # oracle: equal to the limit is not an excess
expect(rv_verdict(limited, [rv_good(rv_n(), BoundRelation.LowerBound)], [])).to_equal("Unproved")  # oracle: a symbolic bound has no constant to compare
step("Render the expression when the evidence carries no rendered text")
var blank = rv_good(rv_mul([rv_n(), rv_n()]), BoundRelation.LowerBound)
blank.rendered_expression = ""
val shown = verify_resource_contract_v1(rv_linear_contract(), [blank], [])
expect(shown.explanation).to_contain("length(n) * length(n)")
val named = verify_resource_contract_v1(rv_linear_contract(), [rv_good(rv_mul([rv_n(), rv_n()]), BoundRelation.LowerBound)], [])
expect(named.explanation).to_contain("shown")
```

</details>

### contract verification: verification and unproved reasons

#### verifies upper bounds that fit the declared class and concrete limit

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Offer upper bounds below, at and above the declared linear class
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(rv_c(5), BoundRelation.UpperBound)], []) equals `"Verified")  # oracle: constant is below linear`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.UpperBound)], []) equals `Verified`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.Exact)], []) equals `Verified`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.TightBound)], []) equals `Verified`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(rv_mul([rv_n(), rv_n()]), BoundRelation.UpperBound)], []) equals `"Unproved")  # oracle: quadratic does not fit linear`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(rv_mul([rv_n(), rv_log(rv_n())]), BoundRelation.UpperBound)], []) equals `"Unproved")  # oracle: equal degree with a larger log power does not fit`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(rv_log(rv_n()), BoundRelation.UpperBound)], []) equals `"Verified")  # oracle: log n is below linear`
- Verify a linearithmic contract against n log n
   - Expected: rv_verdict(nlogn_contract, [rv_good(rv_mul([rv_n(), rv_log(rv_n())]), BoundRelation.UpperBound)], []) equals `"Verified")  # oracle: equal degree and equal log power fit`
- Verify against a concrete limit
   - Expected: rv_verdict(limited, [rv_good(rv_c(100), BoundRelation.UpperBound)], []) equals `"Verified")  # oracle: a constant at the limit fits`
   - Expected: rv_verdict(limited, [rv_good(rv_c(101), BoundRelation.UpperBound)], []) equals `"Unproved")  # oracle: a constant above the limit does not fit and an upper b... (full value in folded executable source)`
   - Expected: rv_verdict(limited, [rv_good(rv_n(), BoundRelation.UpperBound)], []) equals `"Unproved")  # oracle: a symbolic bound cannot be shown to respect a concrete... (full value in folded executable source)`
- Read the verification text
   - Expected: check.rule_code equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Offer upper bounds below, at and above the declared linear class")
expect(rv_verdict(rv_linear_contract(), [rv_good(rv_c(5), BoundRelation.UpperBound)], [])).to_equal("Verified")  # oracle: constant is below linear
expect(rv_verdict(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.UpperBound)], [])).to_equal("Verified")
expect(rv_verdict(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.Exact)], [])).to_equal("Verified")
expect(rv_verdict(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.TightBound)], [])).to_equal("Verified")
expect(rv_verdict(rv_linear_contract(), [rv_good(rv_mul([rv_n(), rv_n()]), BoundRelation.UpperBound)], [])).to_equal("Unproved")  # oracle: quadratic does not fit linear
expect(rv_verdict(rv_linear_contract(), [rv_good(rv_mul([rv_n(), rv_log(rv_n())]), BoundRelation.UpperBound)], [])).to_equal("Unproved")  # oracle: equal degree with a larger log power does not fit
expect(rv_verdict(rv_linear_contract(), [rv_good(rv_log(rv_n()), BoundRelation.UpperBound)], [])).to_equal("Verified")  # oracle: log n is below linear
step("Verify a linearithmic contract against n log n")
val nlogn_contract = rv_contract(rv_mul([rv_n(), rv_log(rv_n())]), 1, Option.None, BoundRegime.WorstCase, false)
expect(rv_verdict(nlogn_contract, [rv_good(rv_mul([rv_n(), rv_log(rv_n())]), BoundRelation.UpperBound)], [])).to_equal("Verified")  # oracle: equal degree and equal log power fit
step("Verify against a concrete limit")
val limited = rv_contract(rv_n(), 1, Option.Some(100), BoundRegime.WorstCase, false)
expect(rv_verdict(limited, [rv_good(rv_c(100), BoundRelation.UpperBound)], [])).to_equal("Verified")  # oracle: a constant at the limit fits
expect(rv_verdict(limited, [rv_good(rv_c(101), BoundRelation.UpperBound)], [])).to_equal("Unproved")  # oracle: a constant above the limit does not fit and an upper bound cannot refute
expect(rv_verdict(limited, [rv_good(rv_n(), BoundRelation.UpperBound)], [])).to_equal("Unproved")  # oracle: a symbolic bound cannot be shown to respect a concrete limit
step("Read the verification text")
val check = verify_resource_contract_v1(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.UpperBound)], [])
expect(check.rule_code).to_equal("")
expect(check.explanation).to_contain("Verified linear")
expect(check.witness_or_reason).to_contain("provenance=prov-1")
var blank = rv_good(rv_n(), BoundRelation.UpperBound)
blank.rendered_expression = ""
expect(verify_resource_contract_v1(rv_linear_contract(), [blank], []).explanation).to_contain("length(n)")  # oracle: the expression is rendered when no text was recorded
```

</details>

#### refuses to verify with untrusted, incomplete, unknown or wrong-regime evidence

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Break one verification guard at a time on an otherwise valid upper bound
   - Expected: rv_verdict(rv_linear_contract(), [partial], []) equals `Unproved`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(rv_add([rv_n(), rv_unknown()]), BoundRelation.UpperBound)], []) equals `Unproved`
   - Expected: rv_verdict(rv_linear_contract(), [measured], []) equals `"Unproved")  # oracle: measured evidence is not a static proof`
   - Expected: rv_verdict(rv_linear_contract(), [expected], []) equals `"Unproved")  # oracle: an expected bound does not establish a worst-case cont... (full value in folded executable source)`
   - Expected: rv_verdict(rv_contract(rv_n(), 1, Option.None, BoundRegime.Expected, false), [expected], []) equals `"Verified")  # oracle: the same bound establishes an expected-time contract`
   - Expected: rv_verdict(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.Estimate)], []) equals `"Unproved")  # oracle: an estimate proves nothing`
- Take the first matching evidence that verifies, skipping earlier non-matching rows
   - Expected: rv_verdict(rv_linear_contract(), [partial, rv_good(rv_n(), BoundRelation.UpperBound)], []) equals `"Verified")  # oracle: one valid row among invalid ones is enough`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Break one verification guard at a time on an otherwise valid upper bound")
val partial = rv_ev(rv_n(), BoundRelation.UpperBound, BoundRegime.WorstCase, AnalysisResultStatus.Partial, BoundOrigin.Inferred)
expect(rv_verdict(rv_linear_contract(), [partial], [])).to_equal("Unproved")
expect(rv_verdict(rv_linear_contract(), [rv_good(rv_add([rv_n(), rv_unknown()]), BoundRelation.UpperBound)], [])).to_equal("Unproved")
val measured = rv_ev(rv_n(), BoundRelation.UpperBound, BoundRegime.WorstCase, AnalysisResultStatus.Complete, BoundOrigin.Measured)
expect(rv_verdict(rv_linear_contract(), [measured], [])).to_equal("Unproved")  # oracle: measured evidence is not a static proof
val expected = rv_ev(rv_n(), BoundRelation.UpperBound, BoundRegime.Expected, AnalysisResultStatus.Complete, BoundOrigin.Inferred)
expect(rv_verdict(rv_linear_contract(), [expected], [])).to_equal("Unproved")  # oracle: an expected bound does not establish a worst-case contract
expect(rv_verdict(rv_contract(rv_n(), 1, Option.None, BoundRegime.Expected, false), [expected], [])).to_equal("Verified")  # oracle: the same bound establishes an expected-time contract
expect(rv_verdict(rv_linear_contract(), [rv_good(rv_n(), BoundRelation.Estimate)], [])).to_equal("Unproved")  # oracle: an estimate proves nothing
step("Take the first matching evidence that verifies, skipping earlier non-matching rows")
expect(rv_verdict(rv_linear_contract(), [partial, rv_good(rv_n(), BoundRelation.UpperBound)], [])).to_equal("Verified")  # oracle: one valid row among invalid ones is enough
```

</details>

#### explains each kind of unproved outcome with honest wording

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Provide no evidence for the resource
- Provide incomplete, unknown, wrong-regime, plain-upper and other evidence
- Join the reasons of two evidence rows
- Check the verdict text never says violated
   - Expected: check.rule_code equals `PERF-CONTRACT-002`
   - Expected: check.explanation does not contain `violated`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Provide no evidence for the resource")
expect(rv_reason(rv_linear_contract(), [])).to_contain("no modeled work bound evidence")
step("Provide incomplete, unknown, wrong-regime, plain-upper and other evidence")
val partial = rv_ev(rv_n(), BoundRelation.UpperBound, BoundRegime.WorstCase, AnalysisResultStatus.Partial, BoundOrigin.Inferred)
expect(rv_reason(rv_linear_contract(), [partial])).to_contain("incomplete or unknown term")
expect(rv_reason(rv_linear_contract(), [partial])).to_contain("status=Partial")
expect(rv_reason(rv_linear_contract(), [rv_good(rv_unknown(), BoundRelation.UpperBound)])).to_contain("incomplete or unknown term")
val expected = rv_ev(rv_n(), BoundRelation.UpperBound, BoundRegime.Expected, AnalysisResultStatus.Complete, BoundOrigin.Inferred)
expect(rv_reason(rv_linear_contract(), [expected])).to_contain("does not establish WorstCase")
val loose = rv_good(rv_mul([rv_n(), rv_n()]), BoundRelation.UpperBound)
expect(rv_reason(rv_linear_contract(), [loose])).to_contain("looser than required bound")
val estimate = rv_good(rv_n(), BoundRelation.Estimate)
expect(rv_reason(rv_linear_contract(), [estimate])).to_contain("is insufficient")
step("Join the reasons of two evidence rows")
expect(rv_reason(rv_linear_contract(), [loose, estimate])).to_contain("; ")  # oracle: one reason per matching row, separated by semicolons
step("Check the verdict text never says violated")
val check = verify_resource_contract_v1(rv_linear_contract(), [loose], [])
expect(check.rule_code).to_equal("PERF-CONTRACT-002")
expect(check.explanation).to_contain("unproved under current model")
expect(check.explanation.contains("violated")).to_equal(false)  # oracle: C15 forbids claiming a violation without a witness
```

</details>

#### checks a function summary against its contract and rejects a mismatched function

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Verify a summary of the same function
   - Expected: verify_function_resource_contract_v1(rv_linear_contract(), good, []).verdict.name() equals `Verified`
- Verify a summary that belongs to another function
   - Expected: check.verdict.name() equals `"Unproved")  # oracle: evidence for another function proves nothing here`
   - Expected: check.rule_code equals `PERF-CONTRACT-002`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Verify a summary of the same function")
val good = rv_summary("pkg.f", [rv_good(rv_n(), BoundRelation.UpperBound)])
expect(verify_function_resource_contract_v1(rv_linear_contract(), good, []).verdict.name()).to_equal("Verified")
step("Verify a summary that belongs to another function")
val other = rv_summary("pkg.other", [rv_good(rv_n(), BoundRelation.UpperBound)])
val check = verify_function_resource_contract_v1(rv_linear_contract(), other, [])
expect(check.verdict.name()).to_equal("Unproved")  # oracle: evidence for another function proves nothing here
expect(check.rule_code).to_equal("PERF-CONTRACT-002")
expect(check.witness_or_reason).to_contain("pkg.other")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 16 |
| Active scenarios | 16 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-012`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `d222b2513c5201d8394dd79b6b526afb36eb8784e613319c6b91d5c60ec5b5b0`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `d222b2513c5201d8394dd79b6b526afb36eb8784e613319c6b91d5c60ec5b5b0`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `d222b2513c5201d8394dd79b6b526afb36eb8784e613319c6b91d5c60ec5b5b0`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/resource_contract_verifier_unit_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/resource_contract_verifier_unit_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/resource_contract_verifier_unit_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
