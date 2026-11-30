# node_lifecycle_phase_cells_mcdc_spec

> Phase cells are the compiler's wait-free hand-off between a phase that produces a

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# node_lifecycle_phase_cells_mcdc_spec

Phase cells are the compiler's wait-free hand-off between a phase that produces a

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/coverage/node_lifecycle_phase_cells_mcdc_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Phase cells are the compiler's wait-free hand-off between a phase that produces a
value for a module and the phases that consume it: a cell is declared pending, then
frozen as published or failed, and a consumer may wait on at most one cell with cycles
refused. Readers are compiler authors who schedule phases on top of the cell table.
Plan: doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md
Category: Infrastructure.
## Operator workflow
bin/simple test test/01_unit/compiler/data/coverage/node_lifecycle_phase_cells_mcdc_spec.spl
## Compatibility and limitations
The node-construction state machine in the same module is covered by its own spec; this
one pins only the phase cell table.
## Verification guidance and troubleshooting
A RED await scenario prints the cycle path; the arrows name the consumers in order.

## Scenarios

### Phase cell declaration

#### declares a cell once and refuses empty names

- Declare a cell, declare it again, and declare with an empty phase and an empty module
- Verify the refusals and the key shape
   - Expected: phase_cell_key_v1("parse", "m") equals `parse:m`
   - Expected: phase_cell_value_v1(table, "parse:m") equals `"")  # oracle: a pending cell has no value`
   - Expected: phase_cell_value_v1(table, "missing:m") equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-01
step("Declare a cell, declare it again, and declare with an empty phase and an empty module")
val table = table_with([("parse", "m")])
val again = phase_cell_declare_v1(table, "parse", "m")
val no_phase = phase_cell_declare_v1(table, "", "m")
val no_module = phase_cell_declare_v1(table, "parse", "")
step("Verify the refusals and the key shape")
expect(phase_cell_key_v1("parse", "m")).to_equal("parse:m")
expect(again.unwrap_err()).to_contain("already declared")
expect(no_phase.unwrap_err()).to_contain("needs a phase and a module")
expect(no_module.unwrap_err()).to_contain("needs a phase and a module")
expect(phase_cell_value_v1(table, "parse:m")).to_equal("")  # oracle: a pending cell has no value
expect(phase_cell_value_v1(table, "missing:m")).to_equal("")
```

</details>

### Phase cell settling

#### publishes a value once and refuses a second settle

- Publish, publish again, fail a published cell, and settle an undeclared cell
- Verify the value, the refusals and the state codes
   - Expected: phase_cell_value_v1(published.0, "parse:m") equals `ident-1`
   - Expected: phase_cell_state_code_v1(published.0.cells["parse:m"].state) equals `1)  # oracle: Published is code 1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-01
step("Publish, publish again, fail a published cell, and settle an undeclared cell")
val table = table_with([("parse", "m")])
val published = phase_cell_publish_v1(table, "parse:m", "ident-1").unwrap()
val again = phase_cell_publish_v1(published.0, "parse:m", "ident-2")
val fail_after = phase_cell_fail_v1(published.0, "parse:m", "late")
val undeclared = phase_cell_publish_v1(table, "nope:m", "x")
val empty_value = phase_cell_publish_v1(table, "parse:m", "")
step("Verify the value, the refusals and the state codes")
expect(phase_cell_value_v1(published.0, "parse:m")).to_equal("ident-1")
expect(phase_cell_state_code_v1(published.0.cells["parse:m"].state)).to_equal(1)  # oracle: Published is code 1
expect(again.unwrap_err()).to_contain("already published")
expect(fail_after.unwrap_err()).to_contain("already published")
expect(undeclared.unwrap_err()).to_contain("not declared")
expect(empty_value.unwrap_err()).to_contain("needs an identity")
```

</details>

#### fails a cell with a default or given reason and refuses a second settle

- Fail with no reason, fail with a reason, fail a failed cell
- Verify the recorded reasons and the refusal
   - Expected: defaulted.0.cells["parse:m"].failure equals `producer failed`
   - Expected: given.0.cells["lower:m"].failure equals `boom`
   - Expected: phase_cell_state_code_v1(given.0.cells["lower:m"].state) equals `2)  # oracle: Failed is code 2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-01
step("Fail with no reason, fail with a reason, fail a failed cell")
val table = table_with([("parse", "m"), ("lower", "m")])
val defaulted = phase_cell_fail_v1(table, "parse:m", "").unwrap()
val given = phase_cell_fail_v1(table, "lower:m", "boom").unwrap()
val twice = phase_cell_fail_v1(defaulted.0, "parse:m", "again")
step("Verify the recorded reasons and the refusal")
expect(defaulted.0.cells["parse:m"].failure).to_equal("producer failed")
expect(given.0.cells["lower:m"].failure).to_equal("boom")
expect(phase_cell_state_code_v1(given.0.cells["lower:m"].state)).to_equal(2)  # oracle: Failed is code 2
expect(twice.unwrap_err()).to_contain("already failed")
```

</details>

### Phase cell waiting

#### reports ready and failed producers immediately

- Await a published and a failed producer
- Verify the outcomes carry the value and the reason
   - Expected: phase_await_outcome_code_v1(ready.1) equals `2`
   - Expected: phase_await_value_v1(ready.1) equals `v`
   - Expected: phase_await_outcome_code_v1(broken.1) equals `3`
   - Expected: phase_await_value_v1(broken.1) equals `broke`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-01
step("Await a published and a failed producer")
val table = table_with([("a", "m"), ("b", "m")])
val published = phase_cell_publish_v1(table, "a:m", "v").unwrap().0
val failed = phase_cell_fail_v1(published, "b:m", "broke").unwrap().0
val ready = phase_cell_await_v1(failed, "c", "a:m").unwrap()
val broken = phase_cell_await_v1(failed, "c", "b:m").unwrap()
step("Verify the outcomes carry the value and the reason")
expect(phase_await_outcome_code_v1(ready.1)).to_equal(2)
expect(phase_await_value_v1(ready.1)).to_equal("v")
expect(phase_await_outcome_code_v1(broken.1)).to_equal(3)
expect(phase_await_value_v1(broken.1)).to_equal("broke")
```

</details>

#### parks a consumer on a pending producer and releases it on settle

- Await a pending producer twice from different consumers, then publish
- Verify the waiting outcome, the registered waiters, and that both were released
   - Expected: phase_await_outcome_code_v1(first.1) equals `1`
   - Expected: phase_await_value_v1(first.1) equals ``
   - Expected: phase_cell_awaiting_v1(second.0, "c1") equals `a:m`
   - Expected: phase_cell_awaiting_v1(second.0, "unknown") equals ``
   - Expected: published.1 equals `["c1", "c2"])  # oracle: both consumers were parked`
   - Expected: phase_cell_awaiting_v1(published.0, "c1") equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-01
step("Await a pending producer twice from different consumers, then publish")
val table = table_with([("a", "m")])
val first = phase_cell_await_v1(table, "c1", "a:m").unwrap()
val second = phase_cell_await_v1(first.0, "c2", "a:m").unwrap()
val published = phase_cell_publish_v1(second.0, "a:m", "v").unwrap()
step("Verify the waiting outcome, the registered waiters, and that both were released")
expect(phase_await_outcome_code_v1(first.1)).to_equal(1)
expect(phase_await_value_v1(first.1)).to_equal("")
expect(phase_cell_awaiting_v1(second.0, "c1")).to_equal("a:m")
expect(phase_cell_awaiting_v1(second.0, "unknown")).to_equal("")
expect(published.1).to_equal(["c1", "c2"])  # oracle: both consumers were parked
expect(phase_cell_awaiting_v1(published.0, "c1")).to_equal("")
```

</details>

#### refuses an undeclared producer, a second wait by one consumer and a cycle

- Await an undeclared producer, await twice, and close a two-step cycle
- Verify the refusals and the cycle path


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-01
step("Await an undeclared producer, await twice, and close a two-step cycle")
val table = table_with([("a", "m"), ("b", "m")])
val undeclared = phase_cell_await_v1(table, "c", "nope:m")
val first = phase_cell_await_v1(table, "c", "a:m").unwrap().0
val twice = phase_cell_await_v1(first, "c", "b:m")
val chain = phase_cell_await_v1(table, "a:m", "b:m").unwrap().0
val cycle = phase_cell_await_v1(chain, "b:m", "a:m")
step("Verify the refusals and the cycle path")
expect(undeclared.unwrap_err()).to_contain("cannot wait for it")
expect(twice.unwrap_err()).to_contain("awaits one cell at a time")
expect(cycle.unwrap_err()).to_contain("await cycle")
expect(cycle.unwrap_err()).to_contain("b:m -> a:m")
```

</details>

#### does not duplicate a waiter that awaits the same producer again after settling elsewhere

- Await twice from one consumer on a long chain that does not close
- Verify the open chain is accepted
   - Expected: phase_await_outcome_code_v1(three.unwrap().1) equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req NODEATTR-LIFE-01
step("Await twice from one consumer on a long chain that does not close")
val table = table_with([("a", "m"), ("b", "m"), ("c", "m")])
val one = phase_cell_await_v1(table, "x", "a:m").unwrap().0
val two = phase_cell_await_v1(one, "a:m", "b:m").unwrap().0
val three = phase_cell_await_v1(two, "b:m", "c:m")
step("Verify the open chain is accepted")
expect(three.is_ok()).to_be(true)
expect(phase_await_outcome_code_v1(three.unwrap().1)).to_equal(1)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `1e93d073f0bafbeeb747ab1d019775644bff0c9b32ac20580abd80c3d9c9c09e`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `1e93d073f0bafbeeb747ab1d019775644bff0c9b32ac20580abd80c3d9c9c09e`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `1e93d073f0bafbeeb747ab1d019775644bff0c9b32ac20580abd80c3d9c9c09e`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **85/100**; effective score: **85/100**; blockers: **0**.

SSpec documentization score: 85/100
source: 01_unit/compiler/data/coverage/node_lifecycle_phase_cells_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/coverage/node_lifecycle_phase_cells_mcdc_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=80 evidence=85 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/coverage/node_lifecycle_phase_cells_mcdc_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/data/coverage/node_lifecycle_phase_cells_mcdc_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 4 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/data/coverage/node_lifecycle_phase_cells_mcdc_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
doc/06_spec/01_unit/compiler/data/coverage/node_lifecycle_phase_cells_mcdc_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/data/coverage/node_lifecycle_phase_cells_mcdc_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, traceability, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
