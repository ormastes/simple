# MIR optimizer pattern/cost shard investigation

Status: historical shared shard rank 15; two measured candidates rejected, no production behavior change. Inventory revision b44ae2c034e12adbdea7cd1a543f80dccdbe72d1.

## Attribution boundary

Historical Phase 2 run 46301005723-r2 reported a shared 11.042 s MIR-to-object interval for backend_types, MIR optimizer mod, pattern cost_model and pattern_dispatch. The retained receipt directory is no longer locally available for singleton replay. Do not attribute that span to any single file. Current pinned Git object sizes (source byte proxy only):

| Owner | Source bytes |
|---|---:|
| src/compiler/60.mir_opt/mir_opt/mod.spl | 122,714 |
| src/compiler/60.mir_opt/mir_opt/pattern_dispatch.spl | 14,839 |
| src/compiler/60.mir_opt/mir_opt/pattern/cost_model.spl | 1,243 |
| src/compiler/70.backend/backend/backend_types.spl | 16,084 |

Pattern-idom production dispatch is currently quarantined: enabled candidate tests are not the production pipeline. Do not enable rewrites or bypass pass policy to win this benchmark. The active checked-pass owner uses _mir_opt_sorted_order to create a stable ascending permutation of SymbolId indices. It already uses bottom-up merge sort; ties choose the left position.

## Focused actual component ablations

A retained Phase 1 LLVM compiler (SHA-256 c6017b9e37ecbc735bf54c1c0b431adbc731bbf5fd0855b0178db27b11539a7e) emitted native objects from the extracted exact baseline and candidate helpers, using the actual SymbolId declaration. Linked actual core-C runtime. Same binary for both variants; each process checks six 4,097-key arrays for in-bounds unique positions, sorted IDs and stable ties. Independent parity probes cover 0,1,2,3,4,7,8,9,17,31,32,33,257 keys; duplicate/mixed, reverse, ascending, and a signed-ID ordering control. Every native parity probe and measured process passed; this is not full compiler timing or integrated SSpec qualification.

**Candidate A, reusable ping-pong scratch array**: binary SHA-256 fd13be65f3d48cffc48f3b2e5ec5914adec25cd0e46075db48e4eb3a88980fdf; 25 interleaved processes per variant. Mixed/reverse/ascending combined p50 45.406→52.214 ms, p95 55.810→58.313 ms, maximum GNU time RSS 7,124→6,484 KiB. Joint ratio sum approximately 1.955, too close to budget and p50 worsened. Rejected.

**Candidate B, monotone input shortcut with original merge fallback**: binary SHA-256 4cc7547fb7742238bb129b70288bb837559f32ce2e60cbce471c17801d2389d1. 25 interleaved processes per variant for each distinct cohort, identical fixture and bounds checks.

| Cohort | Baseline p50 ms | Candidate p50 ms | Baseline p95 ms | Candidate p95 ms | Baseline/Candidate peak RSS KiB |
|---|---:|---:|---:|---:|---|
| Mixed duplicate | 52.723 | 53.501 | 54.832 | 61.824 | 7096/7124 |
| Reverse | 41.372 | 41.828 | 43.087 | 42.691 | 7120/7096 |
| Ascending | 43.201 | 17.174 | 45.972 | 18.069 | 7124/4564 |
| Combined | 45.686 | 36.370 | 53.868 | 39.599 | 7120/6484 |

Mixed paired time ratio median 1.011, p95 1.128; only 8/25 candidate processes faster. Reverse paired median 1.001. Ascending and combined paired medians 0.397 and 0.803. Although the ascending cohort benefits, the fallback mixed p95 regressed by 12.7%, and there is no measured evidence that actual checked-pass dictionary key order predominantly satisfies the shortcut. Reject rather than claim universal speedup. No source or unrun test changes are submitted.

Raw diagnostic fixture scripts and results retained on the investigation host under C:/dev/wt-perf/mir-opt-sorted-component.py, mir-opt-sorted-component.spl, mir-opt-sorted-bench.py, mir-opt-sorted-bench-cohorts.py, mir-opt-sorted-bench-summary.txt, mir-opt-sorted-bench-raw.tsv, mir-opt-sorted-cohorts-summary.txt and mir-opt-sorted-cohorts-raw.tsv. Candidate B source and unrun speculative integration SSpec were saved as mir-opt-sorted-rejected-source.spl and mir-opt-sorted-rejected-spec.spl.

## Next evidence gate

1. After a current admitted compiler artifact is available, opt in to SIMPLE_COMPILER_PHASE_PROFILE=1 and SIMPLE_FILE_WORKER_BATCH=1. Isolate the four member units, archive a single proven MIR ledger plus toolchain/cache/source identities and use scripts/perf/rank_native_file_receipts.spl. Retain normal batched compile baseline as primary; do not equate shard wall time and CPU time.
2. Profile actual checked-pass module function counts, dictionary key ordering and repeated passes, with separate cold/warm and edit lanes. Verify current pass selection/backend status and record before/after native object and peak memory. Consider a caller-owned order cache only if identical input key set and original key-array positions are proved identical; any module transformation, new key or changed enumeration invalidates the index. No global mutable cache.
3. Preserve existing checked-pass verification and no-op behavior, module immutability, ordering, error precedence, aliases and targets. Extend existing test/01_unit/compiler/mir_opt/mir_opt_capsule_immutability_and_storage_fastpath_spec.spl with real odd-sized ascending/descending module fixtures, plus exact permutation parity for duplicate/negative IDs at helper level. The speculative integrated example was authored but not run; do not count it as PASS.
4. Admit only a new measured improvement across representative mixed/ordered controls with safe bounds and a meaningful joint time/memory benefit. Full compiler rebuild/cross-target qualification remain deferred.
