# Flat AST bridge rank-12 investigation

Status: rejected candidate; bounded replay needed. Pinned revision d41f5a6e481f9a9f269593e9a466f2bd6fdeabc5.

Historical Windows Phase 2 run 46301005723-r2 ranked module_assembly, flat_pool_packed_v1, flat_ast_bridge and HIR context_helpers jointly at 13.110 seconds MIR-to-object elapsed. Shared worker stamps do not identify individual file cost or exclusive CPU time. Working-copy source sizes at the pinned revision: module_assembly 124648 B, flat_pool_packed_v1 60678 B, flat_ast_bridge 4156 B, context_helpers 15145 B. These are source size proxies only.

## Actual candidate and rejection

The packed encoder's _sorted_unique uses stable bottom-up merge sorting of deduplicated strings, comparing UTF-8 byte length first, then byte sequence. The candidate reused two private fixed-length index buffers, in place of a fresh destination on each merge pass. Each pass fills exactly N slots. It also cached invariant lengths in the comparator and merge. Structural temporary index arrays fall from one per merge pass plus the initial array (1 + ceil(log2 N)) to two arrays when N > 1. No language bounds checks, ordering, digest checks or serialization behavior were removed. An authored SSpec checked exact odd-sized UTF-8 canonical ordering, duplicates, roundtrip and byte-identical re-encode. The full SSpec was not run under deferred compiler rebuild.

Component experiments executed exact baseline/candidate sort and UTF-8 conversion owner through retained P1 LLVM code, linked the actual core-C runtime, and used an independent expected ordered string array. All runs checked mixed Unicode, empty and singleton/duplicate controls and exact sorted output. 25 interleaved fresh process trials per variant per size; p95 and peak VmHWM separately measured by the runner. Counts below are component measurements, including workload setup, not compiler stage attribution.

| Variant/workload | Baseline p50/p95 ms | Candidate p50/p95 ms | Baseline/candidate peak KiB | Joint ratio sum |
|---|---:|---:|---:|---:|
| Reuse only, 513 unique names plus repeats, 15 sorts | 35.221/36.676 | 36.741/38.309 | 8640/8152 | 1.988 |
| Buffer reuse + cached lengths, same size | 35.214/39.958 | 36.069/37.869 | 8636/8156 | 1.892 |
| Revised, 4097 unique names plus repeats, 10 sorts | 226.827/247.328 | 231.076/255.368 | 32832/32672 | 2.028 |

All three cohorts returned correct results. The final larger cohort fails the joint time/memory threshold and the median time regresses. Small-size benefits are not robust. Reject candidate rather than claim compile speed or merge. Parent retains the exact candidate diff and test as a local artifact; staged document does not change production.

Local diagnostic receipts: flat-ast-sort-bench-summary.txt, flat-ast-sort-cached-bench-summary.txt, flat-ast-sort-scale-bench-summary.txt and corresponding raw TSV in the isolated evidence workspace. Immutable linked binary SHA256 for the final large cohort: 05a327ae282de6d83d5ee06d1bf9e8707dc8dadc6924a44e7cf369e0138aa2d6. Exact source candidate tree 2bde15e88e32da7080863c18006771cc5038628d; no merged changes.

## Next bounded replay

1. Reuse the native worker's positive single-source attribution (SIMPLE_COMPILER_PHASE_PROFILE=1, SIMPLE_FILE_WORKER_BATCH=1), archive the sealed MIR ledger, and use the existing receipt ranking tool. Replay only this group with identical dependency/cache conditions and source/target/compiler digests. Retain cold project and edit hits separately.
2. On representative actual module source, use existing SIMPLE_PARSE_PHASE_PROFILE=1 to separate parse_module_body, interpolation, placeholder transformations, collection desugar, coverage inventory and bridge. SIMPLE_LEX_PHASE_PROFILE=1 is an additional lexer-only diagnostic pass and must not be enabled for clean timings. SIMPLE_FRONTEND_CACHE_BOUNDARY_PROFILE=1 isolates cache snapshot work on a separate diagnostic lane. Do not attribute elapsed shared worker or parse progress to an individual file without positive evidence.
3. If bridge/module assembly dominates, profile repeated indexed pool retrieval and attribute/manifest projection. If cache snapshot/packed encode dominates, measure actual section and string-pool cardinalities, UTF-8 conversion, digest, and packed write costs before selecting changes. Do not remove visibility, span, provenance, capture diagnostics, digest, or parser/loader guards.
4. Reuse existing executable specs in test/01_unit/compiler/frontend/packed_ast: flat_pool_packed_v1_spec, flat_pool_packed_real_spec, spab_hit_path_spec and transient-scope restore controls. Preserve canonical sorted unique byte order, exact byte-identical encodes for unchanged input, corruption refusal, source identity, node/span ownership, and restoration across cache miss/hit. Add actual targeted regression only once a change passes component tests.
5. Accept only paired time and peak-memory improvement beyond noise; exact output/provenance, no fallback or unchecked bounds alterations. Full compiler performance remains unqualified until the user-deferred rebuild.
