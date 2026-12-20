# Concurrent documentation contracts

> Library maintainers use these scenarios to keep the live mutex and owner-local

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Concurrent documentation contracts

Library maintainers use these scenarios to keep the live mutex and owner-local

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/concurrent/concurrent_doc_contracts_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Library maintainers use these scenarios to keep the live mutex and owner-local
collection examples executable while preserving the retired actor boundary.

## Scope and prerequisites

REQ-SSPEC-UNIT covers these focused regression examples. Run from the repository
root with SIMPLE_BINARY selecting the compiler and SIMPLE_LIB its source tree.
The selected compiler must execute Simple programs and the host temporary
directory must be writable.

## Operator workflow and expected results

Run `simple test test/01_unit/lib/concurrent/concurrent_doc_contracts_spec.spl --no-db --no-session-daemon --mode=interpreter`.
Read only examples 3 and 5 from the actual concurrent module, append each to
its owner source using the canonical source-doctest context, and execute it.
The mutex example must observe two protected increments. The typed collection
example must retrieve Alice and report that age exists. A separate consumer
must be refused when importing the private retired actor constructor.

## Evidence and limits

Each child must produce its expected result or exact actor visibility marker;
an arbitrary nonzero exit is not evidence of a correct refusal. Four historical
actor workflows are explicitly retired and not run, rather than counted as
passing actor functionality. These interpreter cases do not qualify actor
scheduling, native code, lock-free storage, or MC/DC coverage.

## Troubleshooting and history

Missing SIMPLE_BINARY or temporary-file errors are infrastructure failures.
Inspect child diagnostics when a live example fails. Authored on 2026-11-30
for concurrent_doctest_contract_drift_2026_11_30; retain the two already-passing
unmodified concurrent examples without repeating them.

## Scenarios

### Concurrent documentation contracts

#### executes the protected counter example with with_lock

- Run the actual mutex example in its source-doctest context


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Run the actual mutex example in its source-doctest context")
check_concurrent_live_example("3", "concurrent-mutex-example-ok")
```

</details>

#### executes the owner-local typed HashMap example

- Run the actual owner-local collection example and assertions


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Run the actual owner-local collection example and assertions")
check_concurrent_live_example("5", "concurrent-map-example-ok")
```

</details>

#### refuses public use of the retired actor constructor

- Attempt the real public-consumer import of the retired constructor
   - Expected: code != 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Attempt the real public-consumer import of the retired constructor")
val program = "use std.nogc_async_mut.concurrent.actor.{{actor_spawn}}\nval actor = actor_spawn(\\message: message)\n"
val (stdout, stderr, code) = run_concurrent_doc_program("retired-actor-consumer", program)
val diagnostics = stdout + stderr
expect(code != 0).to_equal(true)
expect(diagnostics).to_contain("private fn `actor_spawn`")
expect(diagnostics).to_contain("concurrent.actor")
expect(diagnostics).to_contain("not visible")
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

- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `5ccfe122e9fd302e104a8bedaa37efd9494233493dd21777bbf6e17fe79aeb9a`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `5ccfe122e9fd302e104a8bedaa37efd9494233493dd21777bbf6e17fe79aeb9a`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `5ccfe122e9fd302e104a8bedaa37efd9494233493dd21777bbf6e17fe79aeb9a`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **90/100**; effective score: **90/100**; blockers: **0**.

SSpec documentization score: 90/100
source: 01_unit/lib/concurrent/concurrent_doc_contracts_spec.spl
mirror: doc/06_spec/01_unit/lib/concurrent/concurrent_doc_contracts_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/concurrent/concurrent_doc_contracts_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/concurrent/concurrent_doc_contracts_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/concurrent/concurrent_doc_contracts_spec.spl:79:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'executes the protected counter example with with_lock' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/concurrent/concurrent_doc_contracts_spec.spl:84:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'executes the owner-local typed HashMap example' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/concurrent/concurrent_doc_contracts_spec.spl:89:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'refuses public use of the retired actor constructor' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/concurrent/concurrent_doc_contracts_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/lib/concurrent/concurrent_doc_contracts_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions, unsupported/limitations
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
