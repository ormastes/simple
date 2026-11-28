# node_lifecycle_contracts_spec

> Contract for whole-node construction facts over the one canonical data-schema

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# node_lifecycle_contracts_spec

Contract for whole-node construction facts over the one canonical data-schema

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/data/node_lifecycle_contracts_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Contract for whole-node construction facts over the one canonical data-schema
resolver, and for the per-module phase cells that publish frozen results. A node
under construction starts Pending, records each attribute as initialized exactly
once, and may finish only when every attribute of the selected view has been
committed; a declared default is not an executed initializer. An unresolved drop
is diagnosed and an explicit discard is recorded once. Stale or mismatched
schemas, non-canonical ids and truncated bitmaps are refused. Phase cells are
write-once and awaitable: a waiter registered before publication is released in
registration order, a failure releases waiters with the failure, and an await
cycle is reported with its path. Readers are the compiler authors who own
`src/compiler/00.common/data/node_lifecycle_contracts.spl` and the build-runner
authors who consume the phase cells.
## Operator workflow
Run `bin/simple test test/01_unit/compiler/data/node_lifecycle_contracts_spec.spl`.
Construction scenarios resolve a two-attribute `Binary` schema with
`node_lifecycle_test_schema` and drive the `node_construction_*_v1` transitions;
phase-cell scenarios drive `phase_cell_*_v1` on an immutable table value.
## Compatibility and limitations
These tests do not establish owned cleanup or compiler must-resolve enforcement:
they pin the construction facts and the cell table only. Phase cells here are an
in-memory value; publishing across processes is out of scope.
## Verification guidance and troubleshooting
A failing construction scenario means a node finished with a missing attribute,
accepted a repeated or out-of-range initialization, or accepted a schema other
than the one it began with. A failing phase-cell scenario means a second publish
was accepted, waiters were lost or reordered, or an await cycle was registered.

## Scenarios

### Whole-node construction facts

#### retains pending state and assigned slots when finish fails

- Build and finalize a typed node
   - Expected: begin.ok is true
   - Expected: left.ok is true
   - Expected: begin.facts.initialized[0] is false
   - Expected: failed.ok is false
   - Expected: failed.attribute_id equals `2)  # oracle: left is ordinal 1 and was set, so right (ordinal 2) is the firs... (full value in folded executable source)`
   - Expected: failed.facts.initialized equals `[true, false]`
   - Expected: node_construction_state_code_v1(failed.facts.state) equals `0)  # oracle: state code 0 is Pending, the state a failed finish must keep`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-003
step("Build and finalize a typed node")
val schema = node_lifecycle_test_schema()
val begin = node_construction_begin_v1(schema, "Binary")
expect(begin.ok).to_equal(true)
val left = node_construction_record_initialized_v1(schema, begin.facts, 1)
expect(left.ok).to_equal(true)
expect(begin.facts.initialized[0]).to_equal(false)
val failed = node_construction_try_finish_v1(schema, left.facts)
expect(failed.ok).to_equal(false)
expect(failed.attribute_id).to_equal(2)  # oracle: left is ordinal 1 and was set, so right (ordinal 2) is the first missing attribute
expect(failed.facts.initialized).to_equal([true, false])
expect(node_construction_state_code_v1(failed.facts.state)).to_equal(0)  # oracle: state code 0 is Pending, the state a failed finish must keep
```

</details>

#### does not treat a declared default as an executed initializer

- Initialize only left, try to finish, then initialize right and finish again
   - Expected: right.ok is true
   - Expected: ready.ok is true
   - Expected: node_construction_state_code_v1(ready.facts.state) equals `1)  # oracle: state code 1 is Ready`
   - Expected: node_construction_scope_exit_error_v1(ready.facts) equals ``
   - Expected: node_construction_record_discard_v1(schema, ready.facts).ok is false
   - Expected: node_construction_record_initialized_v1(schema, ready.facts, 1).ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-003
step("Initialize only left, try to finish, then initialize right and finish again")
val schema = node_lifecycle_test_schema()
val begin = node_construction_begin_v1(schema, "Binary")
val left = node_construction_record_initialized_v1(schema, begin.facts, 1)
val failed = node_construction_try_finish_v1(schema, left.facts)
expect(failed.reason).to_contain("right")
val right = node_construction_record_initialized_v1(schema, failed.facts, 2)
expect(right.ok).to_equal(true)
val ready = node_construction_try_finish_v1(schema, right.facts)
expect(ready.ok).to_equal(true)
expect(node_construction_state_code_v1(ready.facts.state)).to_equal(1)  # oracle: state code 1 is Ready
expect(node_construction_scope_exit_error_v1(ready.facts)).to_equal("")
expect(node_construction_record_discard_v1(schema, ready.facts).ok).to_equal(false)
expect(node_construction_record_initialized_v1(schema, ready.facts, 1).ok).to_equal(false)
```

</details>

#### rejects duplicate initialization before replacing an owned slot

- Initialize attribute 1, then initialize it a second time
   - Expected: duplicate.ok is false
   - Expected: duplicate.facts.initialized equals `[true, false]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Initialize attribute 1, then initialize it a second time")
val schema = node_lifecycle_test_schema()
val begin = node_construction_begin_v1(schema, "Binary")
val first = node_construction_record_initialized_v1(schema, begin.facts, 1)
expect(node_construction_initializer_error_v1(schema, first.facts, 1)).to_contain("already initialized")
val duplicate = node_construction_record_initialized_v1(schema, first.facts, 1)
expect(duplicate.ok).to_equal(false)
expect(duplicate.facts.initialized).to_equal([true, false])
```

</details>

#### diagnoses unresolved drop and records explicit discard only once

- Leave a node pending at scope exit, discard it, then discard and finish it again
   - Expected: discarded.ok is true
   - Expected: node_construction_scope_exit_error_v1(discarded.facts) equals ``
   - Expected: node_construction_record_discard_v1(schema, discarded.facts).ok is false
   - Expected: node_construction_try_finish_v1(schema, discarded.facts).ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Leave a node pending at scope exit, discard it, then discard and finish it again")
val schema = node_lifecycle_test_schema()
val pending = node_construction_begin_v1(schema, "Binary")
expect(node_construction_scope_exit_error_v1(pending.facts)).to_contain("explicitly discarded")
val discarded = node_construction_record_discard_v1(schema, pending.facts)
expect(discarded.ok).to_equal(true)
expect(node_construction_scope_exit_error_v1(discarded.facts)).to_equal("")
expect(node_construction_record_discard_v1(schema, discarded.facts).ok).to_equal(false)
expect(node_construction_try_finish_v1(schema, discarded.facts).ok).to_equal(false)
```

</details>

#### rejects a changed schema even when attribute counts match

- Resume construction against a second schema that has the same attribute count but a different default
   - Expected: result.ok is false
   - Expected: result.reason equals `construction schema mismatch`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resume construction against a second schema that has the same attribute count but a different default")
val schema = node_lifecycle_test_schema()
val pending = node_construction_begin_v1(schema, "Binary")
val other = node_lifecycle_test_schema("changed_default")
val result = node_construction_record_initialized_v1(other, pending.facts, 1)
expect(result.ok).to_equal(false)
expect(result.reason).to_equal("construction schema mismatch")
```

</details>

#### rejects zero and out-of-bounds canonical IDs and unknown views

- Begin a construction for a missing view, then record attribute ids 0, -1 and 3 on a two-attribute schema
   - Expected: node_construction_begin_v1(schema, "Missing").ok is false
   - Expected: node_construction_record_initialized_v1(schema, pending.facts, 0).ok is false
   - Expected: node_construction_record_initialized_v1(schema, pending.facts, -1).ok is false
   - Expected: node_construction_record_initialized_v1(schema, pending.facts, 3).ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Begin a construction for a missing view, then record attribute ids 0, -1 and 3 on a two-attribute schema")
val schema = node_lifecycle_test_schema()
expect(node_construction_begin_v1(schema, "Missing").ok).to_equal(false)
val pending = node_construction_begin_v1(schema, "Binary")
expect(node_construction_record_initialized_v1(schema, pending.facts, 0).ok).to_equal(false)
expect(node_construction_record_initialized_v1(schema, pending.facts, -1).ok).to_equal(false)
expect(node_construction_record_initialized_v1(schema, pending.facts, 3).ok).to_equal(false)
```

</details>

#### rejects stale surface digests and unsupported versions

- Corrupt the schema digest, then the contract version, and begin a construction
   - Expected: stale.ok is false
   - Expected: node_construction_begin_v1(schema, "Binary").ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Corrupt the schema digest, then the contract version, and begin a construction")
var schema = node_lifecycle_test_schema()
schema.schema_digest = "stale"
val stale = node_construction_begin_v1(schema, "Binary")
expect(stale.ok).to_equal(false)
expect(stale.reason).to_contain("digest")
schema = node_lifecycle_test_schema()
schema.contract_version = 99
expect(node_construction_begin_v1(schema, "Binary").ok).to_equal(false)
```

</details>

#### does not invent a declared view for an empty V1 surface

- Resolve an empty V1 surface and begin a construction for a view that was never declared
   - Expected: begin.ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve an empty V1 surface and begin a construction for a view that was never declared")
val schema = data_schema_resolve_v1(data_schema_authority_v1("compiler.ast", ["compiler.ast"]), [], []).unwrap()
val begin = node_construction_begin_v1(schema, "Empty")
expect(begin.ok).to_equal(false)
expect(begin.reason).to_contain("view is not declared")
```

</details>

#### checks applicability and finishes only the selected view

- Declare left on Binary and right on Unary, begin Binary, then record the Unary attribute and finish
   - Expected: begin.ok is true
   - Expected: wrong_view.ok is false
   - Expected: finished.ok is true
   - Expected: finished.facts.initialized equals `[true, false]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare left on Binary and right on Unary, begin Binary, then record the Unary attribute and finish")
val left = node_lifecycle_test_field("left", "")
var right = node_lifecycle_test_field("right", "")
right.view = "Unary"
val schema = data_schema_resolve_v1(data_schema_authority_v1("compiler.ast", ["compiler.ast"]), [left, right], []).unwrap()
val begin = node_construction_begin_v1(schema, "Binary")
expect(begin.ok).to_equal(true)
val wrong_view = node_construction_record_initialized_v1(schema, begin.facts, 2)
expect(wrong_view.ok).to_equal(false)
expect(wrong_view.reason).to_contain("not applicable")
val initialized = node_construction_record_initialized_v1(schema, begin.facts, 1)
val finished = node_construction_try_finish_v1(schema, initialized.facts)
expect(finished.ok).to_equal(true)
expect(finished.facts.initialized).to_equal([true, false])
```

</details>

#### requires an actual optional-absence initializer commit

- Declare an optional attribute, finish without initializing it, then record the commit and finish
   - Expected: node_construction_try_finish_v1(schema, begin.facts).ok is false
   - Expected: node_construction_try_finish_v1(schema, initialized.facts).ok is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Declare an optional attribute, finish without initializing it, then record the commit and finish")
var field = node_lifecycle_test_field("left", "")
field.requiredness = DataRequirednessV1.Optional
val schema = data_schema_resolve_v1(data_schema_authority_v1("compiler.ast", ["compiler.ast"]), [field], []).unwrap()
val begin = node_construction_begin_v1(schema, "Binary")
expect(node_construction_try_finish_v1(schema, begin.facts).ok).to_equal(false)
val initialized = node_construction_record_initialized_v1(schema, begin.facts, 1)
expect(node_construction_try_finish_v1(schema, initialized.facts).ok).to_equal(true)
```

</details>

#### rejects noncanonical IDs and truncated initialization bitmaps

- Zero a canonical attribute ordinal and begin a construction, then truncate the initialization bitmap and record an attribute
   - Expected: malformed.ok is false
   - Expected: truncated.ok is false
   - Expected: truncated.reason equals `construction schema mismatch`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Zero a canonical attribute ordinal and begin a construction, then truncate the initialization bitmap and record an attribute")
var schema = node_lifecycle_test_schema()
var first = schema.attrs[0]
first.id.ordinal = 0
schema.attrs[0] = first
val malformed = node_construction_begin_v1(schema, "Binary")
expect(malformed.ok).to_equal(false)
expect(malformed.reason).to_contain("canonical attribute identities")
schema = node_lifecycle_test_schema()
var pending = node_construction_begin_v1(schema, "Binary").facts
pending.initialized = []
val truncated = node_construction_record_initialized_v1(schema, pending, 1)
expect(truncated.ok).to_equal(false)
expect(truncated.reason).to_equal("construction schema mismatch")
```

</details>

### Per-module phase cells (write-once, awaitable, cycle-checked)

#### publishes a frozen module exactly once and serves waiters regardless of order

- Declare the HIR cells of two modules and await B's HIR from A before B is published
   - Expected: phase_await_outcome_code_v1(before.1) equals `1)  # oracle: 1 = Waiting (never "not initialized"`
- Publish B once, then verify the waiter is released and a later await reads the same frozen value
   - Expected: published.1 equals `[phase_cell_key_v1("mir", "a")])  # oracle: the registered waiter, in registr... (full value in folded executable source)`
   - Expected: phase_await_outcome_code_v1(after.1) equals `2)  # oracle: 2 = Ready`
   - Expected: phase_await_value_v1(after.1) equals `blob:b1`
   - Expected: phase_await_value_v1(late.1) equals `"blob:b1")  # oracle: completion order does not change what a reader sees`
- Verify a second publish and a late failure are refused, and the cell keeps its first value
   - Expected: twice.is_err() is true
   - Expected: phase_cell_fail_v1(after.0, phase_cell_key_v1("hir", "b"), "late").is_err() is true
   - Expected: phase_cell_value_v1(after.0, phase_cell_key_v1("hir", "b")) equals `blob:b1`
   - Expected: phase_cell_declare_v1(after.0, "hir", "b").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-28
step("Declare the HIR cells of two modules and await B's HIR from A before B is published")
var table = phase_cell_table_new_v1()
table = phase_cell_declare_v1(table, "hir", "a").unwrap()
table = phase_cell_declare_v1(table, "hir", "b").unwrap()
val before = phase_cell_await_v1(table, phase_cell_key_v1("mir", "a"), phase_cell_key_v1("hir", "b")).unwrap()
table = before.0
expect(phase_await_outcome_code_v1(before.1)).to_equal(1)  # oracle: 1 = Waiting (never "not initialized")
step("Publish B once, then verify the waiter is released and a later await reads the same frozen value")
val published = phase_cell_publish_v1(table, phase_cell_key_v1("hir", "b"), "blob:b1").unwrap()
table = published.0
expect(published.1).to_equal([phase_cell_key_v1("mir", "a")])  # oracle: the registered waiter, in registration order
val after = phase_cell_await_v1(table, phase_cell_key_v1("mir", "a"), phase_cell_key_v1("hir", "b")).unwrap()
expect(phase_await_outcome_code_v1(after.1)).to_equal(2)  # oracle: 2 = Ready
expect(phase_await_value_v1(after.1)).to_equal("blob:b1")
val late = phase_cell_await_v1(after.0, phase_cell_key_v1("mir", "c"), phase_cell_key_v1("hir", "b")).unwrap()
expect(phase_await_value_v1(late.1)).to_equal("blob:b1")  # oracle: completion order does not change what a reader sees
step("Verify a second publish and a late failure are refused, and the cell keeps its first value")
val twice = phase_cell_publish_v1(after.0, phase_cell_key_v1("hir", "b"), "blob:b2")
expect(twice.is_err()).to_equal(true)
expect(twice.unwrap_err()).to_contain("already published")
expect(phase_cell_fail_v1(after.0, phase_cell_key_v1("hir", "b"), "late").is_err()).to_equal(true)
expect(phase_cell_value_v1(after.0, phase_cell_key_v1("hir", "b"))).to_equal("blob:b1")
expect(phase_cell_declare_v1(after.0, "hir", "b").is_err()).to_equal(true)  # oracle: one cell per (phase, module)
```

</details>

#### reports an await cycle as a diagnostic with its path and never registers the wait

- Make module A's HIR wait on B's HIR, B's on C's, then let C wait on A
- Verify the cycle names every cell on the path and leaves C without an outstanding wait
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: cycle.is_err() is true
   - Expected: cycle.unwrap_err() equals `await cycle: hir:c -> hir:a -> hir:b -> hir:c`
   - Expected: phase_cell_awaiting_v1(table, phase_cell_key_v1("hir", "c")) equals ``
- Verify a self-await is the shortest cycle
   - Expected: selfish.unwrap_err() equals `await cycle: hir:c -> hir:c`
- Verify a consumer with an outstanding wait cannot open a second one until it is released
   - Expected: second.unwrap_err() equals `'hir:a' already awaits 'hir:b'; a consumer awaits one cell at a time`
   - Expected: phase_cell_awaiting_v1(table, phase_cell_key_v1("hir", "a")) equals `hir:b`
   - Expected: phase_cell_awaiting_v1(released, phase_cell_key_v1("hir", "a")) equals ``
   - Expected: phase_cell_await_v1(released, phase_cell_key_v1("hir", "a"), phase_cell_key_v1("hir", "c")).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-28
step("Make module A's HIR wait on B's HIR, B's on C's, then let C wait on A")
var table = phase_cell_table_new_v1()
for m in ["a", "b", "c"]:
    table = phase_cell_declare_v1(table, "hir", m).unwrap()
table = phase_cell_await_v1(table, phase_cell_key_v1("hir", "a"), phase_cell_key_v1("hir", "b")).unwrap().0
table = phase_cell_await_v1(table, phase_cell_key_v1("hir", "b"), phase_cell_key_v1("hir", "c")).unwrap().0
val cycle = phase_cell_await_v1(table, phase_cell_key_v1("hir", "c"), phase_cell_key_v1("hir", "a"))
step("Verify the cycle names every cell on the path and leaves C without an outstanding wait")
expect(cycle.is_err()).to_equal(true)
expect(cycle.unwrap_err()).to_equal("await cycle: hir:c -> hir:a -> hir:b -> hir:c")
expect(phase_cell_awaiting_v1(table, phase_cell_key_v1("hir", "c"))).to_equal("")
step("Verify a self-await is the shortest cycle")
val selfish = phase_cell_await_v1(table, phase_cell_key_v1("hir", "c"), phase_cell_key_v1("hir", "c"))
expect(selfish.unwrap_err()).to_equal("await cycle: hir:c -> hir:c")
step("Verify a consumer with an outstanding wait cannot open a second one until it is released")
val second = phase_cell_await_v1(table, phase_cell_key_v1("hir", "a"), phase_cell_key_v1("hir", "c"))
expect(second.unwrap_err()).to_equal("'hir:a' already awaits 'hir:b'; a consumer awaits one cell at a time")
expect(phase_cell_awaiting_v1(table, phase_cell_key_v1("hir", "a"))).to_equal("hir:b")
val released = phase_cell_publish_v1(table, phase_cell_key_v1("hir", "b"), "blob-b").unwrap().0
expect(phase_cell_awaiting_v1(released, phase_cell_key_v1("hir", "a"))).to_equal("")
expect(phase_cell_await_v1(released, phase_cell_key_v1("hir", "a"), phase_cell_key_v1("hir", "c")).is_ok()).to_equal(true)
```

</details>

#### publishes a producer failure so waiters are excluded instead of blocked

- Register two waiters on module B, then fail B's HIR
- Verify both waiters are released with the failure and a publish after failure is refused
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: failed.1 equals `[phase_cell_key_v1("mir", "a"), phase_cell_key_v1("mir", "d")]`
   - Expected: phase_await_outcome_code_v1(seen.1) equals `3)  # oracle: 3 = ProducerFailed`
   - Expected: phase_await_value_v1(seen.1) equals `type error in b`
   - Expected: phase_cell_publish_v1(failed.0, phase_cell_key_v1("hir", "b"), "blob:late").is_err() is true
   - Expected: phase_cell_await_v1(failed.0, phase_cell_key_v1("mir", "a"), phase_cell_key_v1("hir", "zzz")).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-ATTR-28
step("Register two waiters on module B, then fail B's HIR")
var table = phase_cell_table_new_v1()
table = phase_cell_declare_v1(table, "hir", "b").unwrap()
table = phase_cell_await_v1(table, phase_cell_key_v1("mir", "a"), phase_cell_key_v1("hir", "b")).unwrap().0
table = phase_cell_await_v1(table, phase_cell_key_v1("mir", "d"), phase_cell_key_v1("hir", "b")).unwrap().0
val failed = phase_cell_fail_v1(table, phase_cell_key_v1("hir", "b"), "type error in b").unwrap()
step("Verify both waiters are released with the failure and a publish after failure is refused")
expect(failed.1).to_equal([phase_cell_key_v1("mir", "a"), phase_cell_key_v1("mir", "d")])
val seen = phase_cell_await_v1(failed.0, phase_cell_key_v1("mir", "a"), phase_cell_key_v1("hir", "b")).unwrap()
expect(phase_await_outcome_code_v1(seen.1)).to_equal(3)  # oracle: 3 = ProducerFailed
expect(phase_await_value_v1(seen.1)).to_equal("type error in b")
expect(phase_cell_publish_v1(failed.0, phase_cell_key_v1("hir", "b"), "blob:late").is_err()).to_equal(true)
expect(phase_cell_await_v1(failed.0, phase_cell_key_v1("mir", "a"), phase_cell_key_v1("hir", "zzz")).is_err()).to_equal(true)  # oracle: an undeclared cell is a diagnostic, not a silent wait
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 14 |
| Active scenarios | 14 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-003`
- `REQ-ATTR-28`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `20ef34d2e8abd9202e962d9085f5df10325479cac6e1115472104060622207e3`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `20ef34d2e8abd9202e962d9085f5df10325479cac6e1115472104060622207e3`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `20ef34d2e8abd9202e962d9085f5df10325479cac6e1115472104060622207e3`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/data/node_lifecycle_contracts_spec.spl
mirror: doc/06_spec/01_unit/compiler/data/node_lifecycle_contracts_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/data/node_lifecycle_contracts_spec.spl:55:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains pending state and assigned slots when finish fails' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/node_lifecycle_contracts_spec.spl:70:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'does not treat a declared default as an executed initializer' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/data/node_lifecycle_contracts_spec.spl:87:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rejects duplicate initialization before replacing an owned slot' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/data/node_lifecycle_contracts_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
