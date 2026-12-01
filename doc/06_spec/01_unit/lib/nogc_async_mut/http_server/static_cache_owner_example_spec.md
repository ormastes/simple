# Static compression cache owner example

> The cache example must be able to load implemented cross-module response builders and the compression dispatcher before exercising its local lookup. The visibility repair changes six modifiers and preserves all function bodies.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Static compression cache owner example

The cache example must be able to load implemented cross-module response builders and the compression dispatcher before exercising its local lookup. The visibility repair changes six modifiers and preserves all function bodies.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Requirements | doc/08_tracking/bug/http_static_cache_import_visibility_2026_11_30.md |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/01_unit/lib/nogc_async_mut/http_server/static_cache_owner_example_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The cache example must be able to load implemented cross-module response
builders and the compression dispatcher before exercising its local lookup.
The visibility repair changes six modifiers and preserves all function bodies.

## Purpose and audience

HTTP library maintainers can verify that the original cache example loads its
implemented response and compression dependencies and observes an empty cache.

## Scope and requirements

REQ-SSPEC-UNIT applies to this focused library regression. It executes only the
failed example from static_file.spl; it does not qualify an HTTP service, prove
compression interoperability, or repeat any passing whole-campaign examples.

## Preconditions and operator workflow

Run from the repository root with SIMPLE_BINARY selecting the actual compiler,
SIMPLE_LIB naming its library, and a writable host temporary directory. Run
`test test/01_unit/lib/nogc_async_mut/http_server/static_cache_owner_example_spec.spl --no-db --no-session-daemon --mode=interpreter`.

## Expected outcome and evidence

The child executes the actual owner source and its first Simple example. Its
cache lookup misses, the cache remains empty, and the child exits zero.

## Examples

Create the documented 128-entry cache with its 16 MiB byte bound, then look up
/index.html with gzip encoding before inserting any entry. The result is
None, the example prints cache miss, and both storage counters remain zero.

## Compatibility and limitations

The same-file composition preserves owner-local classes and private helpers.
This example does not compress a payload or open a listening HTTP socket.

## Troubleshooting and generation history

An import-visibility error identifies the next dependency boundary, not a cache
behavior failure. A missing compiler or temporary directory is a harness error.
Authored for http_static_cache_import_visibility_2026_11_30 on 2026-11-30.

## Scenarios

### Static compression cache documentation

<details>
<summary>Advanced: executes the original empty-cache lookup in its owner context</summary>

#### executes the original empty-cache lookup in its owner context

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
val (stdout, stderr, code) = run_original_static_cache_example()
if code != 0:
    print "static cache same-owner example failed: {stdout}{stderr}"
expect(code).to_equal(0)  # oracle: a successful child compiler exits zero
expect(stdout).to_contain("cache miss")
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/08_tracking/bug/http_static_cache_import_visibility_2026_11_30.md`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `431a924e37d145e674e04e10e462e09fc46f0a5baa1ef7707b42202fe71c3c10`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `431a924e37d145e674e04e10e462e09fc46f0a5baa1ef7707b42202fe71c3c10`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `431a924e37d145e674e04e10e462e09fc46f0a5baa1ef7707b42202fe71c3c10`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **97/100**; effective score: **97/100**; blockers: **0**.

SSpec documentization score: 97/100
source: 01_unit/lib/nogc_async_mut/http_server/static_cache_owner_example_spec.spl
mirror: doc/06_spec/01_unit/lib/nogc_async_mut/http_server/static_cache_owner_example_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=90 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=90
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/nogc_async_mut/http_server/static_cache_owner_example_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/nogc_async_mut/http_server/static_cache_owner_example_spec.spl:85:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'executes the original empty-cache lookup in its owner context' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
<!-- sspec-maintain:scorecard:end -->
