# node_storage_footprint_probe_spec

> Node-storage footprint probe (node-tree storage design, phase B): for a fixed

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# node_storage_footprint_probe_spec

Node-storage footprint probe (node-tree storage design, phase B): for a fixed

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/05_perf/compiler/data/node_storage_footprint_probe_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Node-storage footprint probe (node-tree storage design, phase B): for a fixed
compiler-module set it reports AST pool size, the RSS added by the flat pools,
by the boxed `ParserModule` the flat bridge builds, by HIR lowering and by MIR
lowering, plus the HIR codec blob size (position-independent, one scalar per
line) as the allocator-independent per-node metric. Readers are the storage
owners deciding the default mechanism per node family.
Design: doc/05_design/compiler/data/node_tree_storage.md section 1. Category: Infrastructure.
Requirement: REQ-006 (direct, column and sparse placements keep one typed semantics; the
owner picks only admitted representations, so the footprint is measured per family).
## Operator workflow
SIMPLE_PERF_PROBES=1 systemd-run --user --scope -p MemoryMax=8G <simple> test test/05_perf/compiler/data/node_storage_footprint_probe_spec.spl
Without SIMPLE_PERF_PROBES=1 the example prints "skipped: perf lane" and passes, so whole-tree sweeps do not pay for it.
Record the executing binary (`readlink -f`, `stat -c '%s %y'`) with every table.
## Compatibility and limitations
Interpreter lane. RSS (`memory_usage()`, OS truth) on a non-shrinking
interpreter heap is an upper bound that can read ~0 or negative on reuse; use
the repeated rows for per-phase deltas and the HIR blob bytes per AST node for
ranking. MIR counts include runtime-fallback placeholders because modules are
lowered without their import surfaces. Perf lane only: ~8 minutes.
## Verification guidance and troubleshooting
The example never fails on numbers; it fails only when a phase does not run.

## Scenarios

### Node storage footprint probe

#### reports pool, bridge, HIR and MIR footprint per module

- Parse, bridge, lower to HIR and MIR every probe module and print one PROBE block each
- Verify every phase produced nodes, functions and instructions
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: all_ran is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-006: the footprint of each node family is reported, never asserted as a number
if (env_get_opt("SIMPLE_PERF_PROBES") ?? "") != "1":
    print "skipped: perf lane (set SIMPLE_PERF_PROBES=1 to run the footprint probe)"
    expect(true).to_equal(true)
    return
step("Parse, bridge, lower to HIR and MIR every probe module and print one PROBE block each")
var all_ran = true
for path in PROBE_MODULES:
    if not probe(path):
        all_ran = false
step("Verify every phase produced nodes, functions and instructions")
expect(all_ran).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-006`
- `REQ-006:`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `1c4aa5aa72d772a524a15acf7a08a6d6b466b4564f6d3f2528ed5b57f41c3a68`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `1c4aa5aa72d772a524a15acf7a08a6d6b466b4564f6d3f2528ed5b57f41c3a68`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `1c4aa5aa72d772a524a15acf7a08a6d6b466b4564f6d3f2528ed5b57f41c3a68`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 05_perf/compiler/data/node_storage_footprint_probe_spec.spl
mirror: doc/06_spec/05_perf/compiler/data/node_storage_footprint_probe_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/05_perf/compiler/data/node_storage_footprint_probe_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
