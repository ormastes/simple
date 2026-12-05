# perf_cost_domain_algebra_spec

> Executable specification of the symbolic cost algebra in

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 19 | 19 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_cost_domain_algebra_spec

Executable specification of the symbolic cost algebra in

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/semantics/perf_cost_domain_algebra_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable specification of the symbolic cost algebra in
`src/compiler/35.semantics/perf/cost_domain_v1.spl`: how a `CostExprV1` is
normalized into one canonical form, how that form is rendered as text and as
Big-O, how size parameters and size relations rename variables, and how bound
evidence from independent code regions is composed (sequence, branch, constant
and independent loops, triangular loops, two pointers, grouped traversal,
binary search, hash lookup). Audience: owners of
`src/compiler/35.semantics/perf/` and of every rule that prints a bound.

## Operator workflow
Run `<seed> test test/01_unit/compiler/semantics/perf_cost_domain_algebra_spec.spl`.
Scenarios build `CostExprV1` values directly and compare the rendered text, so
a failure shows the canonical form that changed. Evidence composition scenarios
vary one field of a fixture and read the combined relation, status, regime and
origin.

## Compatibility and limitations
Rendering always normalizes first, so a raw expression that is not canonical
(an empty sum, a callee wrapper) never reaches the printer. Size names print as
`name.length` for lengths unless the name is a conventional size letter
(`n`, `m`, `k`, `N`), and relations only rename a variable when the operator is
`==` or `=`.

## Verification guidance and troubleshooting
A rendering change usually means the normalizer merged or reordered terms
differently. A wrong evidence relation means one of the four combine tables
(relation, status, regime, origin) changed its precedence.

## Scenarios

### cost expression unknown tracking

#### finds an unknown term in any position of any expression kind

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Place one unknown term inside each composite expression kind
   - Expected: cost_expr_has_unknown_v1(u) is true
   - Expected: cost_expr_has_unknown_v1(cd_c(4)) is false
   - Expected: cost_expr_has_unknown_v1(cd_n("n")) is false
   - Expected: cost_expr_has_unknown_v1(CostExprV1.Add([cd_n("n"), u])) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.Add([cd_n("n"), cd_c(1)])) is false
   - Expected: cost_expr_has_unknown_v1(CostExprV1.Multiply([cd_n("n"), u])) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.Multiply([cd_n("n"), cd_n("m")])) is false
   - Expected: cost_expr_has_unknown_v1(CostExprV1.Maximum([cd_n("n"), u])) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.Maximum([cd_n("n"), cd_n("m")])) is false
   - Expected: cost_expr_has_unknown_v1(CostExprV1.LogBound(u)) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.TriangularSum(u)) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.AggregateSize(u, cd_n("n"))) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.AggregateSize(cd_n("g"), u)) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.AggregateSize(cd_n("g"), cd_n("n"))) is false
   - Expected: cost_expr_has_unknown_v1(CostExprV1.KnownCalleeCost("f", u)) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.CallbackTerm("cb", u, cd_n("n"))) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.CallbackTerm("cb", cd_n("n"), u)) is true
   - Expected: cost_expr_has_unknown_v1(CostExprV1.CallbackTerm("cb", cd_n("n"), cd_n("m"))) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Place one unknown term inside each composite expression kind")
val u = cd_u("callee_unresolved")
expect(cost_expr_has_unknown_v1(u)).to_equal(true)  # oracle: an unknown term is unknown
expect(cost_expr_has_unknown_v1(cd_c(4))).to_equal(false)  # oracle: a constant is fully known
expect(cost_expr_has_unknown_v1(cd_n("n"))).to_equal(false)  # oracle: a named size is fully known
expect(cost_expr_has_unknown_v1(CostExprV1.Add([cd_n("n"), u]))).to_equal(true)  # oracle: one unknown term makes the sum unknown
expect(cost_expr_has_unknown_v1(CostExprV1.Add([cd_n("n"), cd_c(1)]))).to_equal(false)  # oracle: a sum of known terms is known
expect(cost_expr_has_unknown_v1(CostExprV1.Multiply([cd_n("n"), u]))).to_equal(true)  # oracle: one unknown factor makes the product unknown
expect(cost_expr_has_unknown_v1(CostExprV1.Multiply([cd_n("n"), cd_n("m")]))).to_equal(false)  # oracle: a product of known factors is known
expect(cost_expr_has_unknown_v1(CostExprV1.Maximum([cd_n("n"), u]))).to_equal(true)  # oracle: one unknown branch makes the maximum unknown
expect(cost_expr_has_unknown_v1(CostExprV1.Maximum([cd_n("n"), cd_n("m")]))).to_equal(false)  # oracle: a maximum of known branches is known
expect(cost_expr_has_unknown_v1(CostExprV1.LogBound(u))).to_equal(true)  # oracle: unknown propagates through log
expect(cost_expr_has_unknown_v1(CostExprV1.TriangularSum(u))).to_equal(true)  # oracle: unknown propagates through a triangular sum
expect(cost_expr_has_unknown_v1(CostExprV1.AggregateSize(u, cd_n("n")))).to_equal(true)  # oracle: an unknown group count makes the aggregate unknown
expect(cost_expr_has_unknown_v1(CostExprV1.AggregateSize(cd_n("g"), u))).to_equal(true)  # oracle: an unknown element total makes the aggregate unknown
expect(cost_expr_has_unknown_v1(CostExprV1.AggregateSize(cd_n("g"), cd_n("n")))).to_equal(false)  # oracle: a known aggregate is known
expect(cost_expr_has_unknown_v1(CostExprV1.KnownCalleeCost("f", u))).to_equal(true)  # oracle: a callee wrapper is as unknown as its substituted cost
expect(cost_expr_has_unknown_v1(CostExprV1.CallbackTerm("cb", u, cd_n("n")))).to_equal(true)  # oracle: an unknown invocation count makes the callback term unknown
expect(cost_expr_has_unknown_v1(CostExprV1.CallbackTerm("cb", cd_n("n"), u))).to_equal(true)  # oracle: an unknown body cost makes the callback term unknown
expect(cost_expr_has_unknown_v1(CostExprV1.CallbackTerm("cb", cd_n("n"), cd_n("m")))).to_equal(false)  # oracle: a known callback term is known
```

</details>

#### collects each distinct non-empty unknown reason once

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Collect reasons from nested expressions that repeat one reason
   - Expected: collect_unknown_reasons_v1(cd_n("n")) equals `[])  # oracle: an expression with no unknown term has no reasons`
   - Expected: collect_unknown_reasons_v1(cd_u("")) equals `[])  # oracle: an empty reason carries no information`
   - Expected: collect_unknown_reasons_v1(a) equals `["alpha"])  # oracle: a single unknown term yields its reason`
   - Expected: collect_unknown_reasons_v1(CostExprV1.Add([a, b, a])) equals `["alpha", "beta"])  # oracle: duplicates are dropped and first-seen order is ... (full value in folded executable source)`
   - Expected: collect_unknown_reasons_v1(CostExprV1.Multiply([a, cd_n("n")])) equals `["alpha"])  # oracle: reasons are collected from product factors`
   - Expected: collect_unknown_reasons_v1(CostExprV1.Maximum([b, a])) equals `["beta", "alpha"])  # oracle: reasons are collected from maximum branches in ... (full value in folded executable source)`
   - Expected: collect_unknown_reasons_v1(CostExprV1.LogBound(a)) equals `["alpha"])  # oracle: reasons pass through log`
   - Expected: collect_unknown_reasons_v1(CostExprV1.TriangularSum(b)) equals `["beta"])  # oracle: reasons pass through a triangular sum`
   - Expected: collect_unknown_reasons_v1(CostExprV1.AggregateSize(a, b)) equals `["alpha", "beta"])  # oracle: both aggregate parts are searched`
   - Expected: collect_unknown_reasons_v1(CostExprV1.KnownCalleeCost("f", a)) equals `["alpha"])  # oracle: reasons pass through a callee wrapper`
   - Expected: collect_unknown_reasons_v1(CostExprV1.CallbackTerm("cb", a, b)) equals `["alpha", "beta"])  # oracle: both callback parts are searched`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-019
step("Collect reasons from nested expressions that repeat one reason")
val a = cd_u("alpha")
val b = cd_u("beta")
expect(collect_unknown_reasons_v1(cd_n("n"))).to_equal([])  # oracle: an expression with no unknown term has no reasons
expect(collect_unknown_reasons_v1(cd_u(""))).to_equal([])  # oracle: an empty reason carries no information
expect(collect_unknown_reasons_v1(a)).to_equal(["alpha"])  # oracle: a single unknown term yields its reason
expect(collect_unknown_reasons_v1(CostExprV1.Add([a, b, a]))).to_equal(["alpha", "beta"])  # oracle: duplicates are dropped and first-seen order is kept
expect(collect_unknown_reasons_v1(CostExprV1.Multiply([a, cd_n("n")]))).to_equal(["alpha"])  # oracle: reasons are collected from product factors
expect(collect_unknown_reasons_v1(CostExprV1.Maximum([b, a]))).to_equal(["beta", "alpha"])  # oracle: reasons are collected from maximum branches in order
expect(collect_unknown_reasons_v1(CostExprV1.LogBound(a))).to_equal(["alpha"])  # oracle: reasons pass through log
expect(collect_unknown_reasons_v1(CostExprV1.TriangularSum(b))).to_equal(["beta"])  # oracle: reasons pass through a triangular sum
expect(collect_unknown_reasons_v1(CostExprV1.AggregateSize(a, b))).to_equal(["alpha", "beta"])  # oracle: both aggregate parts are searched
expect(collect_unknown_reasons_v1(CostExprV1.KnownCalleeCost("f", a))).to_equal(["alpha"])  # oracle: reasons pass through a callee wrapper
expect(collect_unknown_reasons_v1(CostExprV1.CallbackTerm("cb", a, b))).to_equal(["alpha", "beta"])  # oracle: both callback parts are searched
```

</details>

### cost normalization

#### keeps constants, rejects negative constants and bounds depth and width

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Normalize constants
   - Expected: cd_r(cd_c(7)) equals `"7")  # oracle: a non-negative constant is unchanged`
   - Expected: cd_r(cd_c(-1)) equals `"unknown(negative_cost_constant)")  # oracle: a cost can never be negative, s... (full value in folded executable source)`
   - Expected: PERF_MAX_COST_DEPTH_V1 equals `16)  # oracle: depth budget is 16 levels`
   - Expected: PERF_MAX_COST_TERMS_V1 equals `64)  # oracle: width budget is 64 terms`
- Nest a sum 20 levels deep
   - Expected: cd_r(cd_nest_add(5)) equals `"n + 5*m")  # oracle: five nested additions of m collapse to one coefficient`
- Exceed the term budget with a flat sum, a flat product and a flat maximum, and with nested sums
   - Expected: cd_r(CostExprV1.Add(wide_terms)) equals `"unknown(expression_budget_exceeded)")  # oracle: 65 terms is over the 64-ter... (full value in folded executable source)`
   - Expected: cd_r(CostExprV1.Multiply(wide_terms)) equals `"unknown(expression_budget_exceeded)")  # oracle: 65 factors is over the budget`
   - Expected: cd_r(CostExprV1.Maximum(wide_terms)) equals `"unknown(expression_budget_exceeded)")  # oracle: 65 branches is over the budget`
   - Expected: cd_r(CostExprV1.Add([CostExprV1.Add(half_a), CostExprV1.Add(half_b)])) equals `"unknown(expression_budget_exceeded)")  # oracle: two nested sums of 40 flatt... (full value in folded executable source)`
   - Expected: cd_r(CostExprV1.Multiply([CostExprV1.Multiply(half_a), CostExprV1.Multiply(half_b)])) equals `"unknown(expression_budget_exceeded)")  # oracle: nested products flatten bef... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Normalize constants")
expect(cd_r(cd_c(7))).to_equal("7")  # oracle: a non-negative constant is unchanged
expect(cd_r(cd_c(-1))).to_equal("unknown(negative_cost_constant)")  # oracle: a cost can never be negative, so the term is unknown
expect(PERF_MAX_COST_DEPTH_V1).to_equal(16)  # oracle: depth budget is 16 levels
expect(PERF_MAX_COST_TERMS_V1).to_equal(64)  # oracle: width budget is 64 terms
step("Nest a sum 20 levels deep")
expect(cd_r(cd_nest_add(20))).to_contain("unknown(expression_budget_exceeded)")  # oracle: below 16 levels the normalizer gives up and says so
expect(cd_r(cd_nest_add(5))).to_equal("n + 5*m")  # oracle: five nested additions of m collapse to one coefficient
step("Exceed the term budget with a flat sum, a flat product and a flat maximum, and with nested sums")
var wide_terms: [CostExprV1] = []
var i = 0
while i < 65:
    wide_terms.push(cd_n("v" + i.to_text()))
    i = i + 1
expect(cd_r(CostExprV1.Add(wide_terms))).to_equal("unknown(expression_budget_exceeded)")  # oracle: 65 terms is over the 64-term budget
expect(cd_r(CostExprV1.Multiply(wide_terms))).to_equal("unknown(expression_budget_exceeded)")  # oracle: 65 factors is over the budget
expect(cd_r(CostExprV1.Maximum(wide_terms))).to_equal("unknown(expression_budget_exceeded)")  # oracle: 65 branches is over the budget
var half_a: [CostExprV1] = []
var half_b: [CostExprV1] = []
var j = 0
while j < 40:
    half_a.push(cd_n("a" + j.to_text()))
    half_b.push(cd_n("b" + j.to_text()))
    j = j + 1
expect(cd_r(CostExprV1.Add([CostExprV1.Add(half_a), CostExprV1.Add(half_b)]))).to_equal("unknown(expression_budget_exceeded)")  # oracle: two nested sums of 40 flatten to 80 terms, which is over budget
expect(cd_r(CostExprV1.Multiply([CostExprV1.Multiply(half_a), CostExprV1.Multiply(half_b)]))).to_equal("unknown(expression_budget_exceeded)")  # oracle: nested products flatten before the budget check
```

</details>

#### flattens sums and merges equal bodies into coefficients

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Normalize sums
   - Expected: cd_r(CostExprV1.Add([])) equals `"0")  # oracle: an empty sum is zero`
   - Expected: cd_r(CostExprV1.Add([cd_c(2), cd_c(3)])) equals `"5")  # oracle: constants add`
   - Expected: cd_r(CostExprV1.Add([cd_c(0)])) equals `"0")  # oracle: a zero-only sum is zero`
   - Expected: cd_r(CostExprV1.Add([cd_n("n"), cd_c(0)])) equals `"n")  # oracle: adding zero changes nothing and a single term is returned bare`
   - Expected: cd_r(CostExprV1.Add([cd_n("n"), cd_n("m")])) equals `"n + m")  # oracle: distinct bodies stay distinct in order`
   - Expected: cd_r(CostExprV1.Add([cd_n("n"), cd_c(5)])) equals `"n + 5")  # oracle: the constant part is appended last`
   - Expected: cd_r(CostExprV1.Add([cd_n("n"), cd_n("n")])) equals `"2*n")  # oracle: equal bodies merge into a coefficient`
   - Expected: cd_r(CostExprV1.Add([CostExprV1.Multiply([cd_c(3), cd_n("n")]), cd_n("n")])) equals `"4*n")  # oracle: an existing coefficient is added to`
   - Expected: cd_r(CostExprV1.Add([cd_n("n"), CostExprV1.Add([cd_n("m"), cd_n("n")])])) equals `"2*n + m")  # oracle: nested sums flatten before merging`
   - Expected: cd_r(CostExprV1.Add([cd_u("x"), cd_u("x")])) equals `"unknown(x) + unknown(x)")  # oracle: unknown terms are never merged, so dupl... (full value in folded executable source)`
   - Expected: cd_r(CostExprV1.Add([CostExprV1.Multiply([cd_c(2), cd_n("n"), cd_n("m")]), CostExprV1.Multiply([cd_n("n"), cd_n("m")])])) equals `"3*n*m")  # oracle: the coefficient split keeps a multi-factor body intact`
   - Expected: cd_r(CostExprV1.Add([CostExprV1.Multiply([cd_n("n"), cd_c(2)]), cd_n("m")])) equals `"2*n + m")  # oracle: a constant factor that is not first is moved to the fro... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Normalize sums")
expect(cd_r(CostExprV1.Add([]))).to_equal("0")  # oracle: an empty sum is zero
expect(cd_r(CostExprV1.Add([cd_c(2), cd_c(3)]))).to_equal("5")  # oracle: constants add
expect(cd_r(CostExprV1.Add([cd_c(0)]))).to_equal("0")  # oracle: a zero-only sum is zero
expect(cd_r(CostExprV1.Add([cd_n("n"), cd_c(0)]))).to_equal("n")  # oracle: adding zero changes nothing and a single term is returned bare
expect(cd_r(CostExprV1.Add([cd_n("n"), cd_n("m")]))).to_equal("n + m")  # oracle: distinct bodies stay distinct in order
expect(cd_r(CostExprV1.Add([cd_n("n"), cd_c(5)]))).to_equal("n + 5")  # oracle: the constant part is appended last
expect(cd_r(CostExprV1.Add([cd_n("n"), cd_n("n")]))).to_equal("2*n")  # oracle: equal bodies merge into a coefficient
expect(cd_r(CostExprV1.Add([CostExprV1.Multiply([cd_c(3), cd_n("n")]), cd_n("n")]))).to_equal("4*n")  # oracle: an existing coefficient is added to
expect(cd_r(CostExprV1.Add([cd_n("n"), CostExprV1.Add([cd_n("m"), cd_n("n")])]))).to_equal("2*n + m")  # oracle: nested sums flatten before merging
expect(cd_r(CostExprV1.Add([cd_u("x"), cd_u("x")]))).to_equal("unknown(x) + unknown(x)")  # oracle: unknown terms are never merged, so duplicated unknowns stay visible
expect(cd_r(CostExprV1.Add([CostExprV1.Multiply([cd_c(2), cd_n("n"), cd_n("m")]), CostExprV1.Multiply([cd_n("n"), cd_n("m")])]))).to_equal("3*n*m")  # oracle: the coefficient split keeps a multi-factor body intact
expect(cd_r(CostExprV1.Add([CostExprV1.Multiply([cd_n("n"), cd_c(2)]), cd_n("m")]))).to_equal("2*n + m")  # oracle: a constant factor that is not first is moved to the front by the product normalizer
```

</details>

#### flattens products, folds constants and honors zero unless an unknown remains

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Normalize products
   - Expected: cd_r(CostExprV1.Multiply([])) equals `"1")  # oracle: an empty product is one`
   - Expected: cd_r(CostExprV1.Multiply([cd_c(2), cd_c(3)])) equals `"6")  # oracle: constants multiply`
   - Expected: cd_r(CostExprV1.Multiply([cd_c(1), cd_n("n")])) equals `"n")  # oracle: multiplying by one changes nothing`
   - Expected: cd_r(CostExprV1.Multiply([cd_n("n"), cd_c(0)])) equals `"0")  # oracle: a known zero factor makes the product zero`
   - Expected: cd_r(CostExprV1.Multiply([cd_c(0), cd_c(5)])) equals `"0")  # oracle: zero times a constant is zero`
   - Expected: cd_r(CostExprV1.Multiply([cd_u("u"), cd_c(0)])) equals `"unknown(u)")  # oracle: zero times an unknown stays unknown, because the unk... (full value in folded executable source)`
   - Expected: cd_r(CostExprV1.Multiply([cd_c(3), cd_n("n"), cd_n("m")])) equals `"3*n*m")  # oracle: the constant leads and symbols keep their order`
   - Expected: cd_r(CostExprV1.Multiply([cd_n("n"), CostExprV1.Multiply([cd_c(2), cd_n("m")])])) equals `"2*n*m")  # oracle: nested products flatten and the constant moves to the front`
   - Expected: cd_r(CostExprV1.Multiply([cd_n("n"), CostExprV1.Add([cd_n("m"), cd_n("k")])])) equals `"n*(m + k)")  # oracle: a sum inside a product is parenthesized`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Normalize products")
expect(cd_r(CostExprV1.Multiply([]))).to_equal("1")  # oracle: an empty product is one
expect(cd_r(CostExprV1.Multiply([cd_c(2), cd_c(3)]))).to_equal("6")  # oracle: constants multiply
expect(cd_r(CostExprV1.Multiply([cd_c(1), cd_n("n")]))).to_equal("n")  # oracle: multiplying by one changes nothing
expect(cd_r(CostExprV1.Multiply([cd_n("n"), cd_c(0)]))).to_equal("0")  # oracle: a known zero factor makes the product zero
expect(cd_r(CostExprV1.Multiply([cd_c(0), cd_c(5)]))).to_equal("0")  # oracle: zero times a constant is zero
expect(cd_r(CostExprV1.Multiply([cd_u("u"), cd_c(0)]))).to_equal("unknown(u)")  # oracle: zero times an unknown stays unknown, because the unknown could be unbounded
expect(cd_r(CostExprV1.Multiply([cd_c(3), cd_n("n"), cd_n("m")]))).to_equal("3*n*m")  # oracle: the constant leads and symbols keep their order
expect(cd_r(CostExprV1.Multiply([cd_n("n"), CostExprV1.Multiply([cd_c(2), cd_n("m")])]))).to_equal("2*n*m")  # oracle: nested products flatten and the constant moves to the front
expect(cd_r(CostExprV1.Multiply([cd_n("n"), CostExprV1.Add([cd_n("m"), cd_n("k")])]))).to_equal("n*(m + k)")  # oracle: a sum inside a product is parenthesized
```

</details>

#### normalizes maximum, log, triangular, aggregate and wrapper expressions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Normalize maxima
   - Expected: cd_r(CostExprV1.Maximum([])) equals `"0")  # oracle: the maximum of nothing is zero`
   - Expected: cd_r(CostExprV1.Maximum([cd_n("n"), cd_n("n")])) equals `"n")  # oracle: equal branches collapse`
   - Expected: cd_r(CostExprV1.Maximum([cd_n("n"), cd_n("m")])) equals `"max(n, m)")  # oracle: distinct branches stay`
   - Expected: cd_r(CostExprV1.Maximum([cd_c(2), cd_c(5)])) equals `"5")  # oracle: constant branches reduce to the largest`
   - Expected: cd_r(CostExprV1.Maximum([cd_c(5), cd_c(2)])) equals `"5")  # oracle: a smaller constant never replaces the largest seen`
   - Expected: cd_r(CostExprV1.Maximum([cd_n("n"), cd_c(3)])) equals `"max(n, 3)")  # oracle: a positive constant branch is kept after the symbolic... (full value in folded executable source)`
   - Expected: cd_r(CostExprV1.Maximum([cd_n("n"), cd_c(0)])) equals `"n")  # oracle: a zero branch never wins over a symbolic one`
   - Expected: cd_r(CostExprV1.Maximum([CostExprV1.Maximum([cd_n("n"), cd_n("m")]), cd_n("k")])) equals `"max(n, m, k)")  # oracle: nested maxima flatten`
- Normalize logarithms and triangular sums
   - Expected: cd_r(CostExprV1.LogBound(cd_c(1))) equals `"1")  # oracle: log of a constant at most one is one operation`
   - Expected: cd_r(CostExprV1.LogBound(cd_c(8))) equals `"log(8)")  # oracle: log of a larger constant is kept symbolic`
   - Expected: cd_r(CostExprV1.LogBound(cd_u("x"))) equals `"unknown(x)")  # oracle: log of an unknown is unknown`
   - Expected: cd_r(CostExprV1.LogBound(cd_n("n"))) equals `"log(n)")  # oracle: log of a size stays symbolic`
   - Expected: cd_r(CostExprV1.TriangularSum(cd_c(0))) equals `"0")  # oracle: the triangular sum of zero is zero`
   - Expected: cd_r(CostExprV1.TriangularSum(cd_c(4))) equals `"10")  # oracle: 1 + 2 + 3 + 4 is 10`
   - Expected: cd_r(CostExprV1.TriangularSum(cd_u("x"))) equals `"unknown(x)")  # oracle: a triangular sum of an unknown is unknown`
   - Expected: cd_r(CostExprV1.TriangularSum(cd_n("n"))) equals `"triangular(n)")  # oracle: a symbolic triangular sum keeps its name`
- Normalize aggregates and wrappers
   - Expected: cd_r(CostExprV1.AggregateSize(CostExprV1.Add([cd_n("g"), cd_n("g")]), cd_n("n"))) equals `"2*g.length + n")  # oracle: both aggregate parts are normalized and printed ... (full value in folded executable source)`
   - Expected: cd_r(CostExprV1.KnownCalleeCost("f", CostExprV1.Add([cd_n("n"), cd_n("n")]))) equals `"2*n")  # oracle: a callee wrapper prints as its substituted cost`
   - Expected: cd_r(CostExprV1.CallbackTerm("cb", cd_n("n"), cd_n("m"))) equals `"n*m")  # oracle: a callback term is invocations times body`
   - Expected: cd_r(CostExprV1.CallbackTerm("cb", cd_c(1), cd_n("m"))) equals `"m")  # oracle: one invocation leaves just the body`
   - Expected: cd_r(CostExprV1.Multiply([cd_n("n"), CostExprV1.AggregateSize(cd_n("g"), cd_n("k"))])) equals `"n*(g.length + k)")  # oracle: an aggregate inside a product is parenthesized`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Normalize maxima")
expect(cd_r(CostExprV1.Maximum([]))).to_equal("0")  # oracle: the maximum of nothing is zero
expect(cd_r(CostExprV1.Maximum([cd_n("n"), cd_n("n")]))).to_equal("n")  # oracle: equal branches collapse
expect(cd_r(CostExprV1.Maximum([cd_n("n"), cd_n("m")]))).to_equal("max(n, m)")  # oracle: distinct branches stay
expect(cd_r(CostExprV1.Maximum([cd_c(2), cd_c(5)]))).to_equal("5")  # oracle: constant branches reduce to the largest
expect(cd_r(CostExprV1.Maximum([cd_c(5), cd_c(2)]))).to_equal("5")  # oracle: a smaller constant never replaces the largest seen
expect(cd_r(CostExprV1.Maximum([cd_n("n"), cd_c(3)]))).to_equal("max(n, 3)")  # oracle: a positive constant branch is kept after the symbolic ones
expect(cd_r(CostExprV1.Maximum([cd_n("n"), cd_c(0)]))).to_equal("n")  # oracle: a zero branch never wins over a symbolic one
expect(cd_r(CostExprV1.Maximum([CostExprV1.Maximum([cd_n("n"), cd_n("m")]), cd_n("k")]))).to_equal("max(n, m, k)")  # oracle: nested maxima flatten
step("Normalize logarithms and triangular sums")
expect(cd_r(CostExprV1.LogBound(cd_c(1)))).to_equal("1")  # oracle: log of a constant at most one is one operation
expect(cd_r(CostExprV1.LogBound(cd_c(8)))).to_equal("log(8)")  # oracle: log of a larger constant is kept symbolic
expect(cd_r(CostExprV1.LogBound(cd_u("x")))).to_equal("unknown(x)")  # oracle: log of an unknown is unknown
expect(cd_r(CostExprV1.LogBound(cd_n("n")))).to_equal("log(n)")  # oracle: log of a size stays symbolic
expect(cd_r(CostExprV1.TriangularSum(cd_c(0)))).to_equal("0")  # oracle: the triangular sum of zero is zero
expect(cd_r(CostExprV1.TriangularSum(cd_c(4)))).to_equal("10")  # oracle: 1 + 2 + 3 + 4 is 10
expect(cd_r(CostExprV1.TriangularSum(cd_u("x")))).to_equal("unknown(x)")  # oracle: a triangular sum of an unknown is unknown
expect(cd_r(CostExprV1.TriangularSum(cd_n("n")))).to_equal("triangular(n)")  # oracle: a symbolic triangular sum keeps its name
step("Normalize aggregates and wrappers")
expect(cd_r(CostExprV1.AggregateSize(CostExprV1.Add([cd_n("g"), cd_n("g")]), cd_n("n")))).to_equal("2*g.length + n")  # oracle: both aggregate parts are normalized and printed with a plus
expect(cd_r(CostExprV1.KnownCalleeCost("f", CostExprV1.Add([cd_n("n"), cd_n("n")])))).to_equal("2*n")  # oracle: a callee wrapper prints as its substituted cost
expect(cd_r(CostExprV1.CallbackTerm("cb", cd_n("n"), cd_n("m")))).to_equal("n*m")  # oracle: a callback term is invocations times body
expect(cd_r(CostExprV1.CallbackTerm("cb", cd_c(1), cd_n("m")))).to_equal("m")  # oracle: one invocation leaves just the body
expect(cd_r(CostExprV1.Multiply([cd_n("n"), CostExprV1.AggregateSize(cd_n("g"), cd_n("k"))]))).to_equal("n*(g.length + k)")  # oracle: an aggregate inside a product is parenthesized
```

</details>

### size parameters and relations

#### names sizes by measure and conventional letters

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Render one size of each measure kind
   - Expected: cd_r(pair.0) equals `pair.1)  # oracle: each measure has one fixed spelling; conventional letters ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Render one size of each measure kind")
val labels: [(CostExprV1, text)] = [
    (CostExprV1.Size("items", SizeMeasureKind.Length), "items.length"),
    (CostExprV1.Size("n", SizeMeasureKind.Length), "n"),
    (CostExprV1.Size("m", SizeMeasureKind.Length), "m"),
    (CostExprV1.Size("k", SizeMeasureKind.Length), "k"),
    (CostExprV1.Size("N", SizeMeasureKind.Length), "N"),
    (CostExprV1.Size("blob", SizeMeasureKind.ByteLength), "bytes(blob)"),
    (CostExprV1.Size("s", SizeMeasureKind.CharCount), "chars(s)"),
    (CostExprV1.Size("tree", SizeMeasureKind.NodeCount), "nodes(tree)"),
    (CostExprV1.Size("tree", SizeMeasureKind.TreeDepth), "depth(tree)"),
    (CostExprV1.Size("g", SizeMeasureKind.VertexCount), "vertices(g)"),
    (CostExprV1.Size("g", SizeMeasureKind.EdgeCount), "edges(g)"),
    (CostExprV1.Size("rows", SizeMeasureKind.GroupCount), "rows.group_count"),
    (CostExprV1.Size("group_count", SizeMeasureKind.GroupCount), "group_count"),
    (CostExprV1.Size("rows", SizeMeasureKind.TotalElements), "rows.total_elements"),
    (CostExprV1.Size("N", SizeMeasureKind.TotalElements), "N"),
    (CostExprV1.Size("total_elements", SizeMeasureKind.TotalElements), "total_elements"),
    (CostExprV1.Size("orders", SizeMeasureKind.DistinctKeys), "distinct_keys(orders)"),
    (CostExprV1.Size("hits", SizeMeasureKind.OutputMatches), "matches(hits)"),
    (CostExprV1.Size("k", SizeMeasureKind.OutputMatches), "k")
]
for pair in labels:
    expect(cd_r(pair.0)).to_equal(pair.1)  # oracle: each measure has one fixed spelling; conventional letters are printed bare
```

</details>

#### renames a size through declared parameters and equality relations

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Declare a canonical variable for a parameter and render with and without it
   - Expected: render_cost_expr_with_params_v1(cd_n("users"), params, []) equals `"U")  # oracle: a declared canonical variable replaces the default label`
   - Expected: render_cost_expr_with_params_v1(CostExprV1.Size("users", SizeMeasureKind.ByteLength), params, []) equals `"bytes(users)")  # oracle: a parameter only applies to its own measure`
   - Expected: render_cost_expr_with_params_v1(cd_n("blank"), params, []) equals `"blank.length")  # oracle: an empty canonical variable is ignored`
   - Expected: render_cost_expr_with_params_v1(cd_n("U"), params, []) equals `"U")  # oracle: a size already named by the canonical variable keeps it`
   - Expected: render_cost_expr_with_params_v1(CostExprV1.Size("U", SizeMeasureKind.ByteLength), params, []) equals `"bytes(U)")  # oracle: the canonical-name lookup also respects the measure`
   - Expected: render_cost_expr_with_params_v1(cd_n(""), empty_named, []) equals `".length")  # oracle: an empty canonical variable never names a size, even wh... (full value in folded executable source)`
- Relate two variables by == and =, with an ignored operator and a self loop
   - Expected: render_cost_expr_with_params_v1(cd_n("orders"), params, eq) equals `"U")  # oracle: O == U renames the orders size to U`
   - Expected: render_cost_expr_with_params_v1(CostExprV1.Multiply([cd_n("users"), cd_n("orders")]), params, eq) equals `"U*U")  # oracle: after the rename both factors print as U`
   - Expected: render_cost_expr_with_params_v1(cd_n("orders"), params, single_eq) equals `"U")  # oracle: a single equals sign is also an equality`
   - Expected: render_cost_expr_with_params_v1(cd_n("orders"), params, bound) equals `"O")  # oracle: an inequality does not rename`
   - Expected: render_cost_expr_with_params_v1(cd_n("orders"), params, self_loop) equals `"O")  # oracle: a variable equal to itself is not a move`
   - Expected: render_cost_expr_with_params_v1(cd_n("orders"), params, unrelated) equals `"O")  # oracle: a relation about another variable does not apply`
- Normalize with relations: the renamed size becomes the other parameter's own size
   - Expected: render_cost_expr_v1(normalized) equals `"users.length")  # oracle: the normalizer rewrites the expression to the rela... (full value in folded executable source)`
   - Expected: render_cost_expr_v1(unmatched) equals `"elsewhere.length")  # oracle: a size with no parameter behind its resolved l... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Declare a canonical variable for a parameter and render with and without it")
val params = [
    SizeParameterV1(param_name: "users", measure: SizeMeasureKind.Length, canonical_var: "U"),
    SizeParameterV1(param_name: "orders", measure: SizeMeasureKind.Length, canonical_var: "O"),
    SizeParameterV1(param_name: "blank", measure: SizeMeasureKind.Length, canonical_var: "")
]
expect(render_cost_expr_with_params_v1(cd_n("users"), params, [])).to_equal("U")  # oracle: a declared canonical variable replaces the default label
expect(render_cost_expr_with_params_v1(CostExprV1.Size("users", SizeMeasureKind.ByteLength), params, [])).to_equal("bytes(users)")  # oracle: a parameter only applies to its own measure
expect(render_cost_expr_with_params_v1(cd_n("blank"), params, [])).to_equal("blank.length")  # oracle: an empty canonical variable is ignored
expect(render_cost_expr_with_params_v1(cd_n("U"), params, [])).to_equal("U")  # oracle: a size already named by the canonical variable keeps it
expect(render_cost_expr_with_params_v1(CostExprV1.Size("U", SizeMeasureKind.ByteLength), params, [])).to_equal("bytes(U)")  # oracle: the canonical-name lookup also respects the measure
val empty_named = [SizeParameterV1(param_name: "x", measure: SizeMeasureKind.Length, canonical_var: "")]
expect(render_cost_expr_with_params_v1(cd_n(""), empty_named, [])).to_equal(".length")  # oracle: an empty canonical variable never names a size, even when the size name is empty too
step("Relate two variables by == and =, with an ignored operator and a self loop")
val eq = [SizeRelationV1(lhs_var: "O", relation_op: "==", rhs_var: "U")]
expect(render_cost_expr_with_params_v1(cd_n("orders"), params, eq)).to_equal("U")  # oracle: O == U renames the orders size to U
expect(render_cost_expr_with_params_v1(CostExprV1.Multiply([cd_n("users"), cd_n("orders")]), params, eq)).to_equal("U*U")  # oracle: after the rename both factors print as U
val single_eq = [SizeRelationV1(lhs_var: "O", relation_op: "=", rhs_var: "U")]
expect(render_cost_expr_with_params_v1(cd_n("orders"), params, single_eq)).to_equal("U")  # oracle: a single equals sign is also an equality
val bound = [SizeRelationV1(lhs_var: "O", relation_op: "<=", rhs_var: "U")]
expect(render_cost_expr_with_params_v1(cd_n("orders"), params, bound)).to_equal("O")  # oracle: an inequality does not rename
val self_loop = [SizeRelationV1(lhs_var: "O", relation_op: "==", rhs_var: "O")]
expect(render_cost_expr_with_params_v1(cd_n("orders"), params, self_loop)).to_equal("O")  # oracle: a variable equal to itself is not a move
val unrelated = [SizeRelationV1(lhs_var: "Z", relation_op: "==", rhs_var: "U")]
expect(render_cost_expr_with_params_v1(cd_n("orders"), params, unrelated)).to_equal("O")  # oracle: a relation about another variable does not apply
step("Normalize with relations: the renamed size becomes the other parameter's own size")
val normalized = normalize_cost_expr_with_relations_v1(cd_n("orders"), params, eq)
expect(render_cost_expr_v1(normalized)).to_equal("users.length")  # oracle: the normalizer rewrites the expression to the related parameter
val unmatched = normalize_cost_expr_with_relations_v1(cd_n("elsewhere"), params, eq)
expect(render_cost_expr_v1(unmatched)).to_equal("elsewhere.length")  # oracle: a size with no parameter behind its resolved label is left alone
```

</details>

#### follows at most eight relation hops

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Chain p0.length == p1.length == ... == p9.length
   - Expected: render_cost_expr_with_params_v1(cd_n("p0"), [], chain) equals `"p8.length")  # oracle: resolution stops after eight hops, so a nine-link cha... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Chain p0.length == p1.length == ... == p9.length")
var chain: [SizeRelationV1] = []
var i = 0
while i < 9:
    chain.push(SizeRelationV1(lhs_var: "p" + i.to_text() + ".length", relation_op: "==", rhs_var: "p" + (i + 1).to_text() + ".length"))
    i = i + 1
expect(render_cost_expr_with_params_v1(cd_n("p0"), [], chain)).to_equal("p8.length")  # oracle: resolution stops after eight hops, so a nine-link chain ends one short
```

</details>

### big-O rendering

#### renders sizes, products, sums and constants as dominant monomials

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Render single terms and products
   - Expected: cd_o(cd_c(5)) equals `"O(1)")  # oracle: a constant is O(1`
   - Expected: cd_o(cd_n("n")) equals `"O(n)")  # oracle: a size is linear`
   - Expected: cd_o(CostExprV1.Multiply([cd_n("n"), cd_n("n")])) equals `"O(n^2)")  # oracle: repeated factors become an exponent`
   - Expected: cd_o(CostExprV1.Multiply([cd_n("n"), cd_n("m")])) equals `"O(n*m)")  # oracle: different sizes stay separate factors`
   - Expected: cd_o(CostExprV1.Multiply([cd_n("n"), cd_n("m"), cd_n("n")])) equals `"O(n^2*m)")  # oracle: the second n merges into the first factor`
- Render sums by dropping dominated monomials
   - Expected: cd_o(CostExprV1.Add([cd_n("n"), CostExprV1.Multiply([cd_n("n"), cd_n("n")])])) equals `"O(n^2)")  # oracle: n is dominated by n squared`
   - Expected: cd_o(CostExprV1.Add([cd_n("n"), cd_n("m")])) equals `"O(n + m)")  # oracle: unrelated sizes are both kept`
   - Expected: cd_o(CostExprV1.Add([cd_n("n"), cd_c(1)])) equals `"O(n)")  # oracle: a constant is dominated by any size`
   - Expected: cd_o(CostExprV1.Add([cd_n("n"), CostExprV1.Multiply([cd_n("n"), cd_n("m")])])) equals `"O(n*m)")  # oracle: n is dominated by n times m`
   - Expected: cd_o(CostExprV1.Add([CostExprV1.Multiply([cd_n("n"), cd_n("n")]), CostExprV1.Multiply([cd_n("n"), cd_n("m")])])) equals `"O(n^2 + n*m)")  # oracle: neither monomial dominates the other`
   - Expected: cd_o(CostExprV1.Add([CostExprV1.Multiply([cd_n("n"), cd_n("m")]), cd_n("m")])) equals `"O(n*m)")  # oracle: m is dominated by n times m`
   - Expected: cd_o(CostExprV1.Add([cd_n("n"), CostExprV1.Multiply([cd_n("m"), cd_n("m")])])) equals `"O(n + m^2)")  # oracle: a monomial missing a factor of the other is not domi... (full value in folded executable source)`
   - Expected: cd_o(CostExprV1.Multiply([CostExprV1.LogBound(cd_n("n")), CostExprV1.LogBound(cd_n("n"))])) equals `"O(log(n)^2)")  # oracle: a repeated log factor is squared like any other factor`
   - Expected: cd_o(CostExprV1.Multiply([cd_n("n"), cd_u("x")])) equals `"O(n*unknown(x))")  # oracle: a product with an unknown factor stays unknown`
   - Expected: cd_o(CostExprV1.Multiply([cd_u("x"), cd_n("n")])) equals `"O(unknown(x)*n)")  # oracle: the unknown flag survives whichever side carrie... (full value in folded executable source)`
   - Expected: cd_o(CostExprV1.Add([CostExprV1.Multiply([cd_n("n"), cd_n("m")]), CostExprV1.Multiply([cd_n("m"), cd_n("n")])])) equals `"O(n*m + m*n)")  # oracle: products written in a different order are differen... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Render single terms and products")
expect(cd_o(cd_c(5))).to_equal("O(1)")  # oracle: a constant is O(1)
expect(cd_o(cd_n("n"))).to_equal("O(n)")  # oracle: a size is linear
expect(cd_o(CostExprV1.Multiply([cd_n("n"), cd_n("n")]))).to_equal("O(n^2)")  # oracle: repeated factors become an exponent
expect(cd_o(CostExprV1.Multiply([cd_n("n"), cd_n("m")]))).to_equal("O(n*m)")  # oracle: different sizes stay separate factors
expect(cd_o(CostExprV1.Multiply([cd_n("n"), cd_n("m"), cd_n("n")]))).to_equal("O(n^2*m)")  # oracle: the second n merges into the first factor
step("Render sums by dropping dominated monomials")
expect(cd_o(CostExprV1.Add([cd_n("n"), CostExprV1.Multiply([cd_n("n"), cd_n("n")])]))).to_equal("O(n^2)")  # oracle: n is dominated by n squared
expect(cd_o(CostExprV1.Add([cd_n("n"), cd_n("m")]))).to_equal("O(n + m)")  # oracle: unrelated sizes are both kept
expect(cd_o(CostExprV1.Add([cd_n("n"), cd_c(1)]))).to_equal("O(n)")  # oracle: a constant is dominated by any size
expect(cd_o(CostExprV1.Add([cd_n("n"), CostExprV1.Multiply([cd_n("n"), cd_n("m")])]))).to_equal("O(n*m)")  # oracle: n is dominated by n times m
expect(cd_o(CostExprV1.Add([CostExprV1.Multiply([cd_n("n"), cd_n("n")]), CostExprV1.Multiply([cd_n("n"), cd_n("m")])]))).to_equal("O(n^2 + n*m)")  # oracle: neither monomial dominates the other
expect(cd_o(CostExprV1.Add([CostExprV1.Multiply([cd_n("n"), cd_n("m")]), cd_n("m")]))).to_equal("O(n*m)")  # oracle: m is dominated by n times m
expect(cd_o(CostExprV1.Add([cd_n("n"), CostExprV1.Multiply([cd_n("m"), cd_n("m")])]))).to_equal("O(n + m^2)")  # oracle: a monomial missing a factor of the other is not dominated
expect(cd_o(CostExprV1.Multiply([CostExprV1.LogBound(cd_n("n")), CostExprV1.LogBound(cd_n("n"))]))).to_equal("O(log(n)^2)")  # oracle: a repeated log factor is squared like any other factor
expect(cd_o(CostExprV1.Multiply([cd_n("n"), cd_u("x")]))).to_equal("O(n*unknown(x))")  # oracle: a product with an unknown factor stays unknown
expect(cd_o(CostExprV1.Multiply([cd_u("x"), cd_n("n")]))).to_equal("O(unknown(x)*n)")  # oracle: the unknown flag survives whichever side carries it
expect(cd_o(CostExprV1.Add([CostExprV1.Multiply([cd_n("n"), cd_n("m")]), CostExprV1.Multiply([cd_n("m"), cd_n("n")])]))).to_equal("O(n*m + m*n)")  # oracle: products written in a different order are different keys, and neither dominates the other
```

</details>

#### renders logarithms, triangular sums, aggregates, maxima and unknowns

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Render logarithmic and triangular terms
   - Expected: cd_o(CostExprV1.LogBound(cd_n("n"))) equals `"O(log(n))")  # oracle: log of a size is a log factor`
   - Expected: cd_o(CostExprV1.Multiply([cd_n("n"), CostExprV1.LogBound(cd_n("n"))])) equals `"O(n*log(n))")  # oracle: n log n keeps both factors`
   - Expected: cd_o(CostExprV1.LogBound(cd_c(8))) equals `"O(1)")  # oracle: log of a constant is constant`
   - Expected: cd_o(CostExprV1.LogBound(cd_u("x"))) equals `"O(unknown(x))")  # oracle: log of an unknown stays unknown`
   - Expected: cd_o(CostExprV1.TriangularSum(cd_n("n"))) equals `"O(n^2)")  # oracle: a triangular sum over n is quadratic`
   - Expected: cd_o(CostExprV1.TriangularSum(CostExprV1.Add([cd_n("n"), cd_n("m")]))) equals `"O(n^2 + m^2)")  # oracle: each monomial of the bound is squared separately`
- Render aggregates, maxima, wrappers and unknown terms
   - Expected: cd_o(CostExprV1.AggregateSize(cd_n("g"), cd_n("n"))) equals `"O(g.length + n)")  # oracle: an aggregate is the sum of its parts`
   - Expected: cd_o(CostExprV1.Maximum([cd_n("n"), cd_n("m")])) equals `"O(n + m)")  # oracle: a maximum is bounded by the sum of its branches`
   - Expected: cd_o(CostExprV1.KnownCalleeCost("f", cd_n("n"))) equals `"O(n)")  # oracle: a callee wrapper is its substituted cost`
   - Expected: cd_o(CostExprV1.CallbackTerm("cb", cd_n("n"), cd_n("m"))) equals `"O(n*m)")  # oracle: a callback term is invocations times body`
   - Expected: cd_o(cd_u("x")) equals `"O(unknown(x))")  # oracle: an unknown term is carried into the notation`
   - Expected: cd_o(CostExprV1.Add([cd_n("n"), cd_u("x")])) equals `"O(n + unknown(x))")  # oracle: an unknown monomial is never dominated`
   - Expected: cd_o(CostExprV1.Add([cd_u("x"), cd_n("n"), CostExprV1.Multiply([cd_n("n"), cd_n("m")])])) equals `"O(unknown(x) + n*m)")  # oracle: known monomials are still pruned around an ... (full value in folded executable source)`
- Nest alternating products and sums 20 levels deep so that nothing flattens
   - Expected: render_big_o_with_params_v1(cd_n("orders"), [SizeParameterV1(param_name: "orders", measure: SizeMeasureKind.Length, canonical_var: "O")], []) equals `"O(O)")  # oracle: Big-O uses the canonical variable names too`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Render logarithmic and triangular terms")
expect(cd_o(CostExprV1.LogBound(cd_n("n")))).to_equal("O(log(n))")  # oracle: log of a size is a log factor
expect(cd_o(CostExprV1.Multiply([cd_n("n"), CostExprV1.LogBound(cd_n("n"))]))).to_equal("O(n*log(n))")  # oracle: n log n keeps both factors
expect(cd_o(CostExprV1.LogBound(cd_c(8)))).to_equal("O(1)")  # oracle: log of a constant is constant
expect(cd_o(CostExprV1.LogBound(cd_u("x")))).to_equal("O(unknown(x))")  # oracle: log of an unknown stays unknown
expect(cd_o(CostExprV1.TriangularSum(cd_n("n")))).to_equal("O(n^2)")  # oracle: a triangular sum over n is quadratic
expect(cd_o(CostExprV1.TriangularSum(CostExprV1.Add([cd_n("n"), cd_n("m")])))).to_equal("O(n^2 + m^2)")  # oracle: each monomial of the bound is squared separately
step("Render aggregates, maxima, wrappers and unknown terms")
expect(cd_o(CostExprV1.AggregateSize(cd_n("g"), cd_n("n")))).to_equal("O(g.length + n)")  # oracle: an aggregate is the sum of its parts
expect(cd_o(CostExprV1.Maximum([cd_n("n"), cd_n("m")]))).to_equal("O(n + m)")  # oracle: a maximum is bounded by the sum of its branches
expect(cd_o(CostExprV1.KnownCalleeCost("f", cd_n("n")))).to_equal("O(n)")  # oracle: a callee wrapper is its substituted cost
expect(cd_o(CostExprV1.CallbackTerm("cb", cd_n("n"), cd_n("m")))).to_equal("O(n*m)")  # oracle: a callback term is invocations times body
expect(cd_o(cd_u("x"))).to_equal("O(unknown(x))")  # oracle: an unknown term is carried into the notation
expect(cd_o(CostExprV1.Add([cd_n("n"), cd_u("x")]))).to_equal("O(n + unknown(x))")  # oracle: an unknown monomial is never dominated
expect(cd_o(CostExprV1.Add([cd_u("x"), cd_n("n"), CostExprV1.Multiply([cd_n("n"), cd_n("m")])]))).to_equal("O(unknown(x) + n*m)")  # oracle: known monomials are still pruned around an unknown one
expect(cd_o(cd_nest_add(20))).to_contain("unknown(expression_budget_exceeded)")  # oracle: an expression beyond the depth budget is reported as budget-exceeded
step("Nest alternating products and sums 20 levels deep so that nothing flattens")
var alternating = cd_n("n")
var level = 0
while level < 20:
    alternating = (if level % 2 == 0: CostExprV1.Multiply([alternating, cd_n("m")]) else: CostExprV1.Add([alternating, cd_n("k")]))
    level = level + 1
expect(cd_o(alternating)).to_contain("unknown(expression_budget_exceeded)")  # oracle: the part beyond the depth budget is reported, not silently dropped
expect(render_big_o_with_params_v1(cd_n("orders"), [SizeParameterV1(param_name: "orders", measure: SizeMeasureKind.Length, canonical_var: "O")], [])).to_equal("O(O)")  # oracle: Big-O uses the canonical variable names too
```

</details>

#### caps the number of monomials a product can expand to

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Multiply two sums of nine distinct sizes
   - Expected: pieces.len() equals `64)  # oracle: 9 times 9 is 81 monomials, but the expansion stops at the 64-t... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-023
step("Multiply two sums of nine distinct sizes")
var left: [CostExprV1] = []
var right: [CostExprV1] = []
var i = 0
while i < 9:
    left.push(cd_n("a" + i.to_text()))
    right.push(cd_n("b" + i.to_text()))
    i = i + 1
val rendered = cd_o(CostExprV1.Multiply([CostExprV1.Add(left), CostExprV1.Add(right)]))
val pieces = rendered.replace("O(", "").replace(")", "").split(" + ")
expect(pieces.len()).to_equal(64)  # oracle: 9 times 9 is 81 monomials, but the expansion stops at the 64-term budget
```

</details>

### superlinear risk check

#### confirms only grounded risks of degree two or more

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Check quadratic, linear and log-squared evidence
   - Expected: bound_is_confirmed_superlinear_risk_v1(quadratic, [], []) is true
   - Expected: bound_is_confirmed_superlinear_risk_v1(cd_work(CostExprV1.Multiply([cd_n("n"), cd_n("m")]), "nm"), [], []) is true
   - Expected: bound_is_confirmed_superlinear_risk_v1(cd_work(cd_n("n"), "lin"), [], []) is false
   - Expected: bound_is_confirmed_superlinear_risk_v1(cd_work(CostExprV1.Multiply([CostExprV1.LogBound(cd_n("n")), CostExprV1.LogBound(cd_n("m"))]), "logs"), [], []) is false
   - Expected: bound_is_confirmed_superlinear_risk_v1(cd_work(CostExprV1.Add([cd_n("n"), cd_u("x")]), "unk"), [], []) is false
   - Expected: bound_is_confirmed_superlinear_risk_v1(cd_work(CostExprV1.Add([cd_u("x"), CostExprV1.Multiply([cd_n("n"), cd_n("n")])]), "mixed"), [], []) is true
- Mark the evidence unknown, cancelled, or loosely bounded
   - Expected: bound_is_confirmed_superlinear_risk_v1(unknown_ev, [], []) is false
   - Expected: bound_is_confirmed_superlinear_risk_v1(cancelled, [], []) is false
   - Expected: bound_is_confirmed_superlinear_risk_v1(partial, [], []) is true
   - Expected: bound_is_confirmed_superlinear_risk_v1(loose, [], []) is false
- Relate two sizes so that they are one variable
   - Expected: bound_is_confirmed_superlinear_risk_v1(cd_work(CostExprV1.Multiply([cd_n("a"), cd_n("b")]), "ab"), params, rels) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-010 REQ-012
step("Check quadratic, linear and log-squared evidence")
val quadratic = cd_work(CostExprV1.Multiply([cd_n("n"), cd_n("n")]), "q")
expect(bound_is_confirmed_superlinear_risk_v1(quadratic, [], [])).to_equal(true)  # oracle: n squared has size degree two
expect(bound_is_confirmed_superlinear_risk_v1(cd_work(CostExprV1.Multiply([cd_n("n"), cd_n("m")]), "nm"), [], [])).to_equal(true)  # oracle: n times m has size degree two across two sizes
expect(bound_is_confirmed_superlinear_risk_v1(cd_work(cd_n("n"), "lin"), [], [])).to_equal(false)  # oracle: a linear bound is not superlinear
expect(bound_is_confirmed_superlinear_risk_v1(cd_work(CostExprV1.Multiply([CostExprV1.LogBound(cd_n("n")), CostExprV1.LogBound(cd_n("m"))]), "logs"), [], [])).to_equal(false)  # oracle: log factors are not size factors
expect(bound_is_confirmed_superlinear_risk_v1(cd_work(CostExprV1.Add([cd_n("n"), cd_u("x")]), "unk"), [], [])).to_equal(false)  # oracle: an unknown monomial is skipped and the rest is linear
expect(bound_is_confirmed_superlinear_risk_v1(cd_work(CostExprV1.Add([cd_u("x"), CostExprV1.Multiply([cd_n("n"), cd_n("n")])]), "mixed"), [], [])).to_equal(true)  # oracle: a known quadratic monomial still counts next to an unknown one
step("Mark the evidence unknown, cancelled, or loosely bounded")
var unknown_ev = quadratic
unknown_ev.status = AnalysisResultStatus.Unknown
expect(bound_is_confirmed_superlinear_risk_v1(unknown_ev, [], [])).to_equal(false)  # oracle: an unknown analysis confirms nothing
var cancelled = quadratic
cancelled.status = AnalysisResultStatus.Cancelled
expect(bound_is_confirmed_superlinear_risk_v1(cancelled, [], [])).to_equal(false)  # oracle: a cancelled analysis confirms nothing
var partial = quadratic
partial.status = AnalysisResultStatus.Partial
expect(bound_is_confirmed_superlinear_risk_v1(partial, [], [])).to_equal(true)  # oracle: a partial analysis can still confirm a risk it did find
var loose = quadratic
loose.assumptions = ["two_pointer_monotone_invariant_unproved_loose_upper_bound"]
expect(bound_is_confirmed_superlinear_risk_v1(loose, [], [])).to_equal(false)  # oracle: C05 an unproved loose two-pointer bound is not a grounded risk
step("Relate two sizes so that they are one variable")
val params = [
    SizeParameterV1(param_name: "a", measure: SizeMeasureKind.Length, canonical_var: "A"),
    SizeParameterV1(param_name: "b", measure: SizeMeasureKind.Length, canonical_var: "B")
]
val rels = [SizeRelationV1(lhs_var: "B", relation_op: "==", rhs_var: "A")]
expect(bound_is_confirmed_superlinear_risk_v1(cd_work(CostExprV1.Multiply([cd_n("a"), cd_n("b")]), "ab"), params, rels)).to_equal(true)  # oracle: a times b with a == b is a squared size
```

</details>

### bound evidence factory and composition

#### builds inferred bounds with the status implied by the expression and deduplicated assumptions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Build a bound from a known and from an unknown expression
   - Expected: known.status equals `AnalysisResultStatus.Complete)  # oracle: a fully known expression gives a co... (full value in folded executable source)`
   - Expected: known.rendered_expression equals `"2*n")  # oracle: the stored expression is the normalized one`
   - Expected: known.assumptions equals `["a", "b"])  # oracle: empty and repeated assumptions are dropped`
   - Expected: known.origin equals `BoundOrigin.Inferred)  # oracle: the factory only makes inferred bounds`
   - Expected: unknown.status equals `AnalysisResultStatus.Unknown)  # oracle: an unknown term makes the whole boun... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Build a bound from a known and from an unknown expression")
val known = make_inferred_bound_v1(PerfResourceDimension.Work, CostExprV1.Add([cd_n("n"), cd_n("n")]), BoundRelation.UpperBound, BoundRegime.WorstCase, "m1", ["a", "", "a", "b"], "p1")
expect(known.status).to_equal(AnalysisResultStatus.Complete)  # oracle: a fully known expression gives a complete bound
expect(known.rendered_expression).to_equal("2*n")  # oracle: the stored expression is the normalized one
expect(known.assumptions).to_equal(["a", "b"])  # oracle: empty and repeated assumptions are dropped
expect(known.origin).to_equal(BoundOrigin.Inferred)  # oracle: the factory only makes inferred bounds
val unknown = make_inferred_bound_v1(PerfResourceDimension.Work, CostExprV1.Add([cd_n("n"), cd_u("x")]), BoundRelation.UpperBound, BoundRegime.WorstCase, "m1", [], "p2")
expect(unknown.status).to_equal(AnalysisResultStatus.Unknown)  # oracle: an unknown term makes the whole bound unknown
```

</details>

#### composes sequential evidence with the right expression, relation, status, regime and origin

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Compose two work bounds
   - Expected: seq.rendered_expression equals `"n + m")  # oracle: sequential work adds`
   - Expected: seq.provenance_id equals `"pa+pb")  # oracle: provenance joins both sides`
   - Expected: seq.assumptions equals `["a1"])  # oracle: equal assumptions are deduplicated`
   - Expected: seq.model_id equals `"model-a")  # oracle: the first bound's model is kept`
- Compose peak-memory bounds
   - Expected: peak.rendered_expression equals `"max(n, m)")  # oracle: peak memory of sequential regions is the maximum, not... (full value in folded executable source)`
   - Expected: peak.relation equals `BoundRelation.TightBound)  # oracle: a maximum of exact values is only tight`
   - Expected: compose_sequential_v1(peak_a, peak_upper).relation equals `BoundRelation.UpperBound)  # oracle: an upper bound on one side leaves an upp... (full value in folded executable source)`
- Combine every relation pair
   - Expected: compose_sequential_v1(left, right).relation equals `row.2)  # oracle: an estimate dominates, exact pairs stay exact, exact with t... (full value in folded executable source)`
- Combine every status pair
   - Expected: compose_sequential_v1(left, right).status equals `row.2)  # oracle: cancelled beats unknown beats partial beats complete`
   - Expected: unknown_expr.status equals `AnalysisResultStatus.Unknown)  # oracle: two complete inputs with an unknown ... (full value in folded executable source)`
   - Expected: unknown_status.status equals `AnalysisResultStatus.Partial)  # oracle: an input that already admitted parti... (full value in folded executable source)`
- Combine every regime pair
   - Expected: compose_sequential_v1(left, right).regime equals `row.2)  # oracle: a worst-case side yields to the other side, equal regimes s... (full value in folded executable source)`
- Combine every origin pair
   - Expected: compose_sequential_v1(left, right).origin equals `row.2)  # oracle: heuristic is the weakest origin, then measured, then import... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 86 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-019
step("Compose two work bounds")
val a = cd_work(cd_n("n"), "pa")
val b = cd_work(cd_n("m"), "pb")
val seq = compose_sequential_v1(a, b)
expect(seq.rendered_expression).to_equal("n + m")  # oracle: sequential work adds
expect(seq.provenance_id).to_equal("pa+pb")  # oracle: provenance joins both sides
expect(seq.assumptions).to_equal(["a1"])  # oracle: equal assumptions are deduplicated
expect(seq.model_id).to_equal("model-a")  # oracle: the first bound's model is kept
step("Compose peak-memory bounds")
val peak_a = cd_ev(PerfResourceDimension.AuxPeakBytes, cd_n("n"), BoundRelation.Exact, BoundRegime.WorstCase, AnalysisResultStatus.Complete, BoundOrigin.Inferred, "xa")
val peak_b = cd_ev(PerfResourceDimension.AuxPeakBytes, cd_n("m"), BoundRelation.Exact, BoundRegime.WorstCase, AnalysisResultStatus.Complete, BoundOrigin.Inferred, "xb")
val peak = compose_sequential_v1(peak_a, peak_b)
expect(peak.rendered_expression).to_equal("max(n, m)")  # oracle: peak memory of sequential regions is the maximum, not the sum
expect(peak.relation).to_equal(BoundRelation.TightBound)  # oracle: a maximum of exact values is only tight
var peak_upper = peak_b
peak_upper.relation = BoundRelation.UpperBound
expect(compose_sequential_v1(peak_a, peak_upper).relation).to_equal(BoundRelation.UpperBound)  # oracle: an upper bound on one side leaves an upper bound
step("Combine every relation pair")
val relations: [(BoundRelation, BoundRelation, BoundRelation)] = [
    (BoundRelation.Estimate, BoundRelation.Exact, BoundRelation.Estimate),
    (BoundRelation.Exact, BoundRelation.Estimate, BoundRelation.Estimate),
    (BoundRelation.Exact, BoundRelation.Exact, BoundRelation.Exact),
    (BoundRelation.Exact, BoundRelation.TightBound, BoundRelation.TightBound),
    (BoundRelation.TightBound, BoundRelation.Exact, BoundRelation.TightBound),
    (BoundRelation.TightBound, BoundRelation.TightBound, BoundRelation.TightBound),
    (BoundRelation.LowerBound, BoundRelation.LowerBound, BoundRelation.LowerBound),
    (BoundRelation.LowerBound, BoundRelation.Exact, BoundRelation.UpperBound),
    (BoundRelation.UpperBound, BoundRelation.Exact, BoundRelation.UpperBound)
]
for row in relations:
    var left = a
    left.relation = row.0
    var right = b
    right.relation = row.1
    expect(compose_sequential_v1(left, right).relation).to_equal(row.2)  # oracle: an estimate dominates, exact pairs stay exact, exact with tight is tight, two lower bounds stay lower, everything else is an upper bound
step("Combine every status pair")
val statuses: [(AnalysisResultStatus, AnalysisResultStatus, AnalysisResultStatus)] = [
    (AnalysisResultStatus.Cancelled, AnalysisResultStatus.Complete, AnalysisResultStatus.Cancelled),
    (AnalysisResultStatus.Complete, AnalysisResultStatus.Cancelled, AnalysisResultStatus.Cancelled),
    (AnalysisResultStatus.Unknown, AnalysisResultStatus.Partial, AnalysisResultStatus.Unknown),
    (AnalysisResultStatus.Complete, AnalysisResultStatus.Unknown, AnalysisResultStatus.Unknown),
    (AnalysisResultStatus.Partial, AnalysisResultStatus.Complete, AnalysisResultStatus.Partial),
    (AnalysisResultStatus.Complete, AnalysisResultStatus.Partial, AnalysisResultStatus.Partial),
    (AnalysisResultStatus.Complete, AnalysisResultStatus.Complete, AnalysisResultStatus.Complete)
]
for row in statuses:
    var left = a
    left.status = row.0
    var right = b
    right.status = row.1
    expect(compose_sequential_v1(left, right).status).to_equal(row.2)  # oracle: cancelled beats unknown beats partial beats complete
val unknown_expr = compose_sequential_v1(cd_work(cd_u("x"), "ux"), b)
expect(unknown_expr.status).to_equal(AnalysisResultStatus.Unknown)  # oracle: two complete inputs with an unknown term in the result are still unknown
val unknown_status = compose_sequential_v1(cd_ev(PerfResourceDimension.Work, cd_u("x"), BoundRelation.UpperBound, BoundRegime.WorstCase, AnalysisResultStatus.Partial, BoundOrigin.Inferred, "up"), b)
expect(unknown_status.status).to_equal(AnalysisResultStatus.Partial)  # oracle: an input that already admitted partial knowledge keeps that status instead of being downgraded to unknown
step("Combine every regime pair")
val regimes: [(BoundRegime, BoundRegime, BoundRegime)] = [
    (BoundRegime.WorstCase, BoundRegime.Expected, BoundRegime.Expected),
    (BoundRegime.Amortized, BoundRegime.WorstCase, BoundRegime.Amortized),
    (BoundRegime.Expected, BoundRegime.Expected, BoundRegime.Expected),
    (BoundRegime.Expected, BoundRegime.Amortized, BoundRegime.ExpectedAmortized),
    (BoundRegime.WorstCase, BoundRegime.WorstCase, BoundRegime.WorstCase)
]
for row in regimes:
    var left = a
    left.regime = row.0
    var right = b
    right.regime = row.1
    expect(compose_sequential_v1(left, right).regime).to_equal(row.2)  # oracle: a worst-case side yields to the other side, equal regimes stay, different non-worst regimes mix into expected-amortized
step("Combine every origin pair")
val origins: [(BoundOrigin, BoundOrigin, BoundOrigin)] = [
    (BoundOrigin.Heuristic, BoundOrigin.Measured, BoundOrigin.Heuristic),
    (BoundOrigin.Inferred, BoundOrigin.Heuristic, BoundOrigin.Heuristic),
    (BoundOrigin.Measured, BoundOrigin.ImportedContract, BoundOrigin.Measured),
    (BoundOrigin.Inferred, BoundOrigin.Measured, BoundOrigin.Measured),
    (BoundOrigin.ImportedContract, BoundOrigin.Inferred, BoundOrigin.ImportedContract),
    (BoundOrigin.Inferred, BoundOrigin.ImportedContract, BoundOrigin.ImportedContract),
    (BoundOrigin.Inferred, BoundOrigin.Inferred, BoundOrigin.Inferred)
]
for row in origins:
    var left = a
    left.origin = row.0
    var right = b
    right.origin = row.1
    expect(compose_sequential_v1(left, right).origin).to_equal(row.2)  # oracle: heuristic is the weakest origin, then measured, then imported, and inferred only when both are inferred
```

</details>

#### composes a conditional as the condition plus the larger branch

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Compose two different branches under a condition
   - Expected: branch.rendered_expression equals `"max(n, m) + 1")  # oracle: the condition cost is added to the maximum of the... (full value in folded executable source)`
   - Expected: branch.relation equals `BoundRelation.UpperBound)  # oracle: different branches can only be bounded f... (full value in folded executable source)`
   - Expected: branch.provenance_id equals `"branch(l|r)")  # oracle: provenance names both branches`
- Compose two equal branches, then an unknown branch
   - Expected: compose_branch_max_v1(cd_c(0), exact_left, exact_right).relation equals `BoundRelation.Exact)  # oracle: two equal exact branches make an exact bound`
   - Expected: unknown.status equals `AnalysisResultStatus.Unknown)  # oracle: an unknown branch leaves the whole c... (full value in folded executable source)`
   - Expected: branch_partial.status equals `AnalysisResultStatus.Partial)  # oracle: a conditional keeps a partial status... (full value in folded executable source)`
   - Expected: compose_branch_max_v1(cd_c(0), cancelled, right).status equals `AnalysisResultStatus.Cancelled)  # oracle: cancellation is preserved`
   - Expected: compose_branch_max_v1(cd_c(0), left, right).regime equals `BoundRegime.WorstCase)  # oracle: two worst-case branches stay worst-case`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Compose two different branches under a condition")
val left = cd_work(cd_n("n"), "l")
val right = cd_work(cd_n("m"), "r")
val branch = compose_branch_max_v1(cd_c(1), left, right)
expect(branch.rendered_expression).to_equal("max(n, m) + 1")  # oracle: the condition cost is added to the maximum of the branches
expect(branch.relation).to_equal(BoundRelation.UpperBound)  # oracle: different branches can only be bounded from above
expect(branch.provenance_id).to_equal("branch(l|r)")  # oracle: provenance names both branches
step("Compose two equal branches, then an unknown branch")
var exact_left = left
exact_left.relation = BoundRelation.Exact
var exact_right = cd_work(cd_n("n"), "r2")
exact_right.relation = BoundRelation.Exact
expect(compose_branch_max_v1(cd_c(0), exact_left, exact_right).relation).to_equal(BoundRelation.Exact)  # oracle: two equal exact branches make an exact bound
val unknown = compose_branch_max_v1(cd_c(0), cd_work(cd_u("x"), "u"), right)
expect(unknown.status).to_equal(AnalysisResultStatus.Unknown)  # oracle: an unknown branch leaves the whole conditional unknown
val branch_partial = compose_branch_max_v1(cd_c(0), cd_ev(PerfResourceDimension.Work, cd_u("x"), BoundRelation.UpperBound, BoundRegime.WorstCase, AnalysisResultStatus.Partial, BoundOrigin.Inferred, "bp"), right)
expect(branch_partial.status).to_equal(AnalysisResultStatus.Partial)  # oracle: a conditional keeps a partial status instead of downgrading it to unknown
var cancelled = left
cancelled.status = AnalysisResultStatus.Cancelled
expect(compose_branch_max_v1(cd_c(0), cancelled, right).status).to_equal(AnalysisResultStatus.Cancelled)  # oracle: cancellation is preserved
expect(compose_branch_max_v1(cd_c(0), left, right).regime).to_equal(BoundRegime.WorstCase)  # oracle: two worst-case branches stay worst-case
```

</details>

<details>
<summary>Advanced: composes constant, independent and triangular loops</summary>

#### composes constant, independent and triangular loops

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Run a body a constant number of times, including a negative count and a peak-memory body
   - Expected: thrice.rendered_expression equals `"3*n")  # oracle: three runs of a linear body cost three times it`
   - Expected: thrice.provenance_id equals `"const_loop(3,body)")  # oracle: provenance records the trip count and body`
   - Expected: negative.status equals `AnalysisResultStatus.Unknown)  # oracle: a negative trip count is nonsense, s... (full value in folded executable source)`
   - Expected: negative.rendered_expression equals `"unknown(negative_trip_count)")  # oracle: the reason is recorded`
   - Expected: compose_loop_constant_bound_v1(5, peak_body).rendered_expression equals `"n")  # oracle: a loop does not multiply peak memory because each pass reuses it`
- Run a body once per element, with and without the every-iteration guarantee
   - Expected: every.rendered_expression equals `"m*n")  # oracle: independent iterations multiply`
   - Expected: every.relation equals `BoundRelation.Exact)  # oracle: a body that holds every iteration keeps its r... (full value in folded executable source)`
   - Expected: compose_loop_independent_v1(iterations, exact_body, false).relation equals `BoundRelation.UpperBound)  # oracle: without the guarantee only an upper boun... (full value in folded executable source)`
   - Expected: every.provenance_id equals `"loop(body)")  # oracle: provenance wraps the body`
   - Expected: compose_loop_independent_v1(iterations, peak_body, true).rendered_expression equals `"n")  # oracle: peak memory is not multiplied by the iteration count`
   - Expected: unknown_body.status equals `AnalysisResultStatus.Partial)  # oracle: an unknown body under known iteratio... (full value in folded executable source)`
   - Expected: unknown_body.relation equals `BoundRelation.UpperBound)  # oracle: an unknown result cannot keep a tight re... (full value in folded executable source)`
   - Expected: compose_loop_independent_v1(cd_u("it"), body, true).status equals `AnalysisResultStatus.Unknown)  # oracle: unknown iterations make the whole bo... (full value in folded executable source)`
- Run a triangular loop over exact, tight and upper-bound steps, and a peak-memory step
   - Expected: tri.rendered_expression equals `"triangular(n)*n")  # oracle: a dependent inner range sums to a triangular nu... (full value in folded executable source)`
   - Expected: tri.relation equals `BoundRelation.TightBound)  # oracle: an exact step gives a tight triangular b... (full value in folded executable source)`
   - Expected: tri.assumptions equals `["a1", "dependent_triangular_range_0_to_i"])  # oracle: the dependent-range a... (full value in folded executable source)`
   - Expected: compose_triangular_loop_v1(cd_n("n"), tight_body).relation equals `BoundRelation.TightBound)  # oracle: a tight step stays tight`
   - Expected: compose_triangular_loop_v1(cd_n("n"), body).relation equals `BoundRelation.UpperBound)  # oracle: an upper-bound step stays an upper bound`
   - Expected: compose_triangular_loop_v1(cd_n("n"), peak_body).rendered_expression equals `"n")  # oracle: peak memory of a triangular loop is the peak of one step`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012
step("Run a body a constant number of times, including a negative count and a peak-memory body")
val body = cd_work(cd_n("n"), "body")
val thrice = compose_loop_constant_bound_v1(3, body)
expect(thrice.rendered_expression).to_equal("3*n")  # oracle: three runs of a linear body cost three times it
expect(thrice.provenance_id).to_equal("const_loop(3,body)")  # oracle: provenance records the trip count and body
val negative = compose_loop_constant_bound_v1(-1, body)
expect(negative.status).to_equal(AnalysisResultStatus.Unknown)  # oracle: a negative trip count is nonsense, so the bound is unknown
expect(negative.rendered_expression).to_equal("unknown(negative_trip_count)")  # oracle: the reason is recorded
val peak_body = cd_ev(PerfResourceDimension.AuxPeakBytes, cd_n("n"), BoundRelation.UpperBound, BoundRegime.WorstCase, AnalysisResultStatus.Complete, BoundOrigin.Inferred, "peak")
expect(compose_loop_constant_bound_v1(5, peak_body).rendered_expression).to_equal("n")  # oracle: a loop does not multiply peak memory because each pass reuses it
step("Run a body once per element, with and without the every-iteration guarantee")
val iterations = cd_n("m")
var exact_body = body
exact_body.relation = BoundRelation.Exact
val every = compose_loop_independent_v1(iterations, exact_body, true)
expect(every.rendered_expression).to_equal("m*n")  # oracle: independent iterations multiply
expect(every.relation).to_equal(BoundRelation.Exact)  # oracle: a body that holds every iteration keeps its relation
expect(compose_loop_independent_v1(iterations, exact_body, false).relation).to_equal(BoundRelation.UpperBound)  # oracle: without the guarantee only an upper bound remains
expect(every.provenance_id).to_equal("loop(body)")  # oracle: provenance wraps the body
expect(compose_loop_independent_v1(iterations, peak_body, true).rendered_expression).to_equal("n")  # oracle: peak memory is not multiplied by the iteration count
val unknown_body = compose_loop_independent_v1(iterations, cd_work(cd_u("x"), "ub"), true)
expect(unknown_body.status).to_equal(AnalysisResultStatus.Partial)  # oracle: an unknown body under known iterations is only partially known
expect(unknown_body.relation).to_equal(BoundRelation.UpperBound)  # oracle: an unknown result cannot keep a tight relation
expect(compose_loop_independent_v1(cd_u("it"), body, true).status).to_equal(AnalysisResultStatus.Unknown)  # oracle: unknown iterations make the whole bound unknown
step("Run a triangular loop over exact, tight and upper-bound steps, and a peak-memory step")
val tri = compose_triangular_loop_v1(cd_n("n"), exact_body)
expect(tri.rendered_expression).to_equal("triangular(n)*n")  # oracle: a dependent inner range sums to a triangular number times the step
expect(tri.relation).to_equal(BoundRelation.TightBound)  # oracle: an exact step gives a tight triangular bound
expect(tri.assumptions).to_equal(["a1", "dependent_triangular_range_0_to_i"])  # oracle: the dependent-range assumption is recorded
var tight_body = body
tight_body.relation = BoundRelation.TightBound
expect(compose_triangular_loop_v1(cd_n("n"), tight_body).relation).to_equal(BoundRelation.TightBound)  # oracle: a tight step stays tight
expect(compose_triangular_loop_v1(cd_n("n"), body).relation).to_equal(BoundRelation.UpperBound)  # oracle: an upper-bound step stays an upper bound
expect(compose_triangular_loop_v1(cd_n("n"), peak_body).rendered_expression).to_equal("n")  # oracle: peak memory of a triangular loop is the peak of one step
```

</details>


</details>

### specialized compositions

#### composes the monotone two-pointer scan as linear only with the invariant

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Compose with and without the monotone invariant
   - Expected: proven.rendered_expression equals `"n + m")  # oracle: with the invariant the pointers move at most n plus m steps`
   - Expected: proven.relation equals `BoundRelation.TightBound)  # oracle: the amortized bound is tight`
   - Expected: proven.regime equals `BoundRegime.Amortized)  # oracle: the bound is amortized`
   - Expected: proven.status equals `AnalysisResultStatus.Complete)  # oracle: a proven invariant gives a complete... (full value in folded executable source)`
   - Expected: proven.assumptions equals `["monotone_inner_pointer_non_resetting"])  # oracle: the invariant is recorde... (full value in folded executable source)`
   - Expected: loose.rendered_expression equals `"n*m")  # oracle: without the invariant the scan is bounded by the product`
   - Expected: loose.relation equals `BoundRelation.UpperBound)  # oracle: the product is only an upper bound`
   - Expected: loose.regime equals `BoundRegime.WorstCase)  # oracle: the product is a worst case`
   - Expected: loose.status equals `AnalysisResultStatus.Partial)  # oracle: an unproved invariant leaves the bou... (full value in folded executable source)`
   - Expected: loose.assumptions equals `["two_pointer_monotone_invariant_unproved_loose_upper_bound"])  # oracle: the... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Compose with and without the monotone invariant")
val proven = compose_monotone_two_pointer_v1(cd_n("n"), cd_n("m"), cd_c(1), true, "tp")
expect(proven.rendered_expression).to_equal("n + m")  # oracle: with the invariant the pointers move at most n plus m steps
expect(proven.relation).to_equal(BoundRelation.TightBound)  # oracle: the amortized bound is tight
expect(proven.regime).to_equal(BoundRegime.Amortized)  # oracle: the bound is amortized
expect(proven.status).to_equal(AnalysisResultStatus.Complete)  # oracle: a proven invariant gives a complete bound
expect(proven.assumptions).to_equal(["monotone_inner_pointer_non_resetting"])  # oracle: the invariant is recorded as the assumption
val loose = compose_monotone_two_pointer_v1(cd_n("n"), cd_n("m"), cd_c(1), false, "tp")
expect(loose.rendered_expression).to_equal("n*m")  # oracle: without the invariant the scan is bounded by the product
expect(loose.relation).to_equal(BoundRelation.UpperBound)  # oracle: the product is only an upper bound
expect(loose.regime).to_equal(BoundRegime.WorstCase)  # oracle: the product is a worst case
expect(loose.status).to_equal(AnalysisResultStatus.Partial)  # oracle: an unproved invariant leaves the bound partial
expect(loose.assumptions).to_equal(["two_pointer_monotone_invariant_unproved_loose_upper_bound"])  # oracle: the loose bound says why it is loose
```

</details>

#### composes grouped traversal, binary search and hash lookup bounds

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Compose a grouped traversal
   - Expected: grouped.rendered_expression equals `"2*g.length + N")  # oracle: per-group overhead times groups plus per-element... (full value in folded executable source)`
   - Expected: grouped.relation equals `BoundRelation.TightBound)  # oracle: partitioned groups give a tight bound`
   - Expected: grouped.assumptions equals `["partitioned_groups_sum_to_total_elements"])  # oracle: the partition assump... (full value in folded executable source)`
- Compose a binary search with a key comparison cost
   - Expected: search.rendered_expression equals `"log(n)*k")  # oracle: log n comparisons each costing the key comparison`
   - Expected: search.relation equals `BoundRelation.UpperBound)  # oracle: the search is an upper bound`
   - Expected: search.regime equals `BoundRegime.WorstCase)  # oracle: binary search is a worst-case bound`
   - Expected: search.assumptions equals `["sorted_random_access_sequence", "modeled_key_comparison_cost"])  # oracle: ... (full value in folded executable source)`
- Compose a hash lookup with key hash and equality costs
   - Expected: lookup.rendered_expression equals `"k + 1")  # oracle: hashing the key plus one equality check`
   - Expected: lookup.regime equals `BoundRegime.Expected)  # oracle: hashing is an expected-case bound`
   - Expected: lookup.assumptions equals `["uniform_hashing_distribution", "equality_consistent_with_hash"])  # oracle:... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-012 REQ-016
step("Compose a grouped traversal")
val grouped = compose_grouped_traversal_v1(cd_n("g"), cd_n("N"), cd_c(2), cd_c(1), "gt")
expect(grouped.rendered_expression).to_equal("2*g.length + N")  # oracle: per-group overhead times groups plus per-element cost times total elements
expect(grouped.relation).to_equal(BoundRelation.TightBound)  # oracle: partitioned groups give a tight bound
expect(grouped.assumptions).to_equal(["partitioned_groups_sum_to_total_elements"])  # oracle: the partition assumption is recorded
step("Compose a binary search with a key comparison cost")
val search = compose_log_search_with_key_cost_v1(cd_n("n"), cd_n("k"), "bs")
expect(search.rendered_expression).to_equal("log(n)*k")  # oracle: log n comparisons each costing the key comparison
expect(search.relation).to_equal(BoundRelation.UpperBound)  # oracle: the search is an upper bound
expect(search.regime).to_equal(BoundRegime.WorstCase)  # oracle: binary search is a worst-case bound
expect(search.assumptions).to_equal(["sorted_random_access_sequence", "modeled_key_comparison_cost"])  # oracle: sortedness and the modeled comparison are assumed
step("Compose a hash lookup with key hash and equality costs")
val lookup = compose_hash_lookup_with_key_cost_v1(cd_n("k"), cd_c(1), "hl")
expect(lookup.rendered_expression).to_equal("k + 1")  # oracle: hashing the key plus one equality check
expect(lookup.regime).to_equal(BoundRegime.Expected)  # oracle: hashing is an expected-case bound
expect(lookup.assumptions).to_equal(["uniform_hashing_distribution", "equality_consistent_with_hash"])  # oracle: uniform hashing and hash-consistent equality are assumed
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 19 |
| Active scenarios | 19 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-012`
- `REQ-019`
- `REQ-023`
- `REQ-010`
- `REQ-016`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `b8b7f0d3fe080027916604d67ab2aae04c72459300d8fc8c28337e194d984596`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `b8b7f0d3fe080027916604d67ab2aae04c72459300d8fc8c28337e194d984596`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `b8b7f0d3fe080027916604d67ab2aae04c72459300d8fc8c28337e194d984596`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/semantics/perf_cost_domain_algebra_spec.spl
mirror: doc/06_spec/01_unit/compiler/semantics/perf_cost_domain_algebra_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/semantics/perf_cost_domain_algebra_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
