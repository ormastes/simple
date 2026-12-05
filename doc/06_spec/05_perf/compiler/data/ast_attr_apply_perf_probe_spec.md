# ast_attr_apply_perf_probe_spec

> Perf probe for node attributes applied to the real AST pool, for the compiler

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# ast_attr_apply_perf_probe_spec

Perf probe for node attributes applied to the real AST pool, for the compiler

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/05_perf/compiler/data/ast_attr_apply_perf_probe_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Perf probe for node attributes applied to the real AST pool, for the compiler
owners of `compiler.core.ast` and the node-attribute placement config (REQ-011:
managed attributes on real Simple AST construction and access). It parses a
fixed large compiler file under the placement config in the env variable
SIMPLE_NODE_ATTR (read by expr_reset) and prints wall time and RSS so that
placements such as `extra=sparse_hash` can be compared against the baseline.

## Operator workflow
Run it as separate processes, alternating off and on, three each:
`SIMPLE_PERF_PROBES=1 SIMPLE_NODE_ATTR=extra=sparse_hash <simple> test <this file>`.
Without `SIMPLE_PERF_PROBES=1` it prints "skipped" and passes, so whole-tree
sweeps do not pay for it. `SIMPLE_NODE_ATTR_COUNT=1` additionally prints the
per-attribute read and write summary; the default is off.

## Compatibility and limitations
Interpreter lane only. RSS comes from `memory_usage()` on a heap that does not
shrink, so a delta is an upper bound. The spec never asserts on time or RSS
numbers; it is a measurement harness, not a regression threshold.

## Verification guidance and troubleshooting
The probe fails only when nothing parsed, which means the parser or the
placement config broke before any node was allocated. Compare the APPLYPERF
lines of the off and on runs for the actual cost.

## Scenarios

### AST attribute apply perf

#### parses the fixed large file and prints time and RSS

- Parse the fixed large compiler file under the configured attribute placement
- Verify the parse produced expression nodes
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: expr_count() > 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-011: the real AST pool is exercised under the configured attribute placement
if (env_get_opt("SIMPLE_PERF_PROBES") ?? "") != "1":
    print "skipped: perf lane"
    expect(true).to_equal(true)
    return
step("Parse the fixed large compiler file under the configured attribute placement")
val source = file_read(PERF_INPUT)
val r0 = memory_usage()
val t0 = rt_time_now_micros()
reset_all_pools()
parser_init_with_path(source, PERF_INPUT)
parse_module_body()
val t1 = rt_time_now_micros()
val r1 = memory_usage()
print "APPLYPERF placement={expr_attr_extra_placement()} exprs={expr_count()} parse_ms={(t1 - t0) / 1000} rss_after={r1} rss_delta={r1 - r0} extra_present={expr_attr_extra_present()} op={expr_attr_op_placement()} op_present={expr_attr_op_present()}"
val access = expr_attr_access_summary()
if access != "":
    print access
step("Verify the parse produced expression nodes")
expect(expr_count() > 0).to_equal(true)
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

- `REQ-011:`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `ce7e61731e0e7000c8410f864a5cfa4b353a24626ed3adffb7c30bb202dc255c`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ce7e61731e0e7000c8410f864a5cfa4b353a24626ed3adffb7c30bb202dc255c`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ce7e61731e0e7000c8410f864a5cfa4b353a24626ed3adffb7c30bb202dc255c`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 05_perf/compiler/data/ast_attr_apply_perf_probe_spec.spl
mirror: doc/06_spec/05_perf/compiler/data/ast_attr_apply_perf_probe_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/05_perf/compiler/data/ast_attr_apply_perf_probe_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
