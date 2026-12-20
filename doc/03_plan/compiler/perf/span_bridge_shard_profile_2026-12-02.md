# Span interning and flat AST bridge: rank 18 investigation

Status: two performance/semantic candidates rejected. Production remains unchanged at release inventory 176b6e4c59cbcf90b240721baf492105ea53a650.

The historical Phase 2 ladder run 46301005723-r2 grouped span_intern_v1, _FlatAstBridge.convert_nodes, declaration_intent_v1 and parser in one 10.579 s shared MIR-to-object interval. That is not an individual-file timing. The retained receipt directory was absent at this investigation. Current checked-out byte sizes (1,316 for span_intern_v1 and 160,609 for convert_nodes) are source size proxies only.

## Exact candidate rejections

span_intern_file_v1 interns a path to a positive ID, preserving the original canonical text and insertion order. Empty path maps to zero. The diagnostic bridge and source-view owners call span_intern_file_str_v1 repeatedly when constructing spans. The existing dictionary hit uses contains_key then index.

Candidate A checks whether the existing last canonical path equals the request before doing the original dictionary lookup. No extra shared cache or unchecked accesses. It is fastest when spans repeatedly use a newly interned file, but older paths pay an extra check. Paired native source-component controls used the actual pinned baseline and candidate interner functions, separate state tables, the retained P1 LLVM producer, and the actual core-C runtime. Each variant had 25 fresh interleaved processes per cohort. Every run verified exact consecutive and interleaved IDs, Unicode, empty/invalid ID behavior, counts and reset.

| Cohort | p50 baseline → candidate (ms) | p95 baseline → candidate (ms) | Maximum peak HWM baseline → candidate (KiB) |
|---|---:|---:|---:|
| 32 files × 5,000 repeated hits | 18.049 → 11.853 | 19.502 → 25.310 | 2288 → 2292 |
| 32 files × 50,000 repeated hits, every tenth an older file | 232.625 → 152.304 | 252.017 → 159.250 | 2292 → 2288 |
| Same long cohort, every hot lookup an older file | 209.054 → 329.207 | 217.456 → 345.388 | 2288 → 2284 |

The +58.8% adverse p95 and near-unchanged memory fail admission. Binary SHA-256: short 22e1ed4369a9f58a290f5318406300a720d49d0ca72d88268a775bca4ce21952; mixed 46b43b2ea5d8364952755c3f4610dd43793b48866b3c71e9811ebc20707beb94; older a20ad0d2a13426878208badb20819134d00702f8341f829372a606c87284564d. No full compiler timing or speed gain claimed.

Candidate B attempted one dictionary get followed by is_some/unwrap. It compiled with the retained P1 producer, but native control 5 failed: the interleaved older path should still return canonical ID 2. No timing admitted. Root cause of the failure is not established; check dictionary Option lowering and raw get semantics on a current source-matched admitted compiler before reconsidering. The baseline retained its original two-probe lookup. Both candidates were removed from production.

## Bounded profiling and qualification

1. Use a fresh isolated native build with the existing worker receipt ranker, SIMPLE_COMPILER_PHASE_PROFILE=1 and SIMPLE_FILE_WORKER_BATCH=1 for individual attribution. Rank only positive source_path proof and observed object-completion interval. Preserve exact compiler digest, runtime family, target, closure and cache identity. Measure the same normal batched baseline separately.
2. Replay the interner component with consecutive, round-robin, older-only and mixed path patterns at 32/128 files and representative AST node counts. Compare paired process p50/p95 and peak HWM. Do not optimize solely a locally correlated path pattern; any fallback regression must be disclosed and pass the independent workload budget.
3. Run the existing hir_column_arena_v1_spec.spl real span roundtrips, and extend its repeated-intern case for Unicode and duplicate identity, empty and out-of-range IDs, reset followed by different insertion order, and interleaved older files. Use exact file IDs and original file text, not only counts. Before accepting a one-probe implementation, the sequence intern Unicode path (ID 1), intern other path (ID 2), re-intern Unicode (ID 1), re-intern other (ID 2) must pass in each supported runtime family.
4. Profile convert_nodes only with representative AST/HIR fixture that includes rebased spans, multiple source files, non-ASCII, nested interpolation and declaration diagnostics. Verify byte offsets, line/column, source paths, AST IDs/order, exact diagnostics and node shape. Do not change global pool ownership or remove span validation based on source size alone.

Local diagnostic reproducibility artifacts: C:/dev/wt-perf/span-intern-{bench,mixed-bench,older-bench,one-probe-mixed}.py and the corresponding summary/raw TSV files (where complete). These are retained investigation artifacts, not integrated test passes. Full compiler rebuild and cross-target qualification remain deferred.
