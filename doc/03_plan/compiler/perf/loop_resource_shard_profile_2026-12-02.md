# Rank 11 loop-resource and HIR-freeze shard profile

Status: historical shared shard measurement; no accepted compiler optimization.

The recorded Phase 2 run 46301005723-r2 reported a shared 13.425 s MIR-to-object interval for four modules. The original retained queue no longer exists in the workspace, so the member object sizes and individual durations cannot be reconstructed. Pinned release source d41f5a6e481f9a9f269593e9a466f2bd6fdeabc5:

| Source | Git blob bytes |
|---|---:|
| src/compiler/00.common/loop_resource_account_v1.spl | 8446 |
| src/compiler/20.hir/target_hir/hir_freeze.spl | 9030 |
| src/compiler/50.mir/loop_module_shape_types_v1.spl | 38786 |
| src/compiler/50.mir/loop_resource_account_v1.spl | 289 |

The last module is a compatibility re-export. Resource reservations use cumulative logical accounting with subtraction before mutation; capacity and invalid/closed checks are mandatory. HIR freeze verifies digest, codec, epoch and exact cached bytes and decodes each read fresh. These are not redundant work to remove.

## Controlled shape-schema experiment

The shape schema returns 173 per-tag constructor rows with only 42 distinct four-field tuples. An isolated alternate grouped OR-pattern implementation generated from exactly those rows was tested without changing production. The retained Linux P1 LLVM compiler (SHA256 c6017b9e37ecbc735bf54c1c0b431adbc731bbf5fd0855b0178db27b11539a7e) compiled baseline and grouped schema plus the exact production enum and schema types; linked against actual core-C runtime. Each executable checked every defined tag's four fields independently and returned exact "PASS all schema tags" with exit 0 and empty stderr.

| Fresh component build (one each, contended host) | Baseline | Grouped |
|---|---:|---:|
| Wall elapsed s | 23.3154 | 22.0728 |
| GNU time maximum RSS KiB | 609436 | 609144 |
| Object bytes | 38168 | 37960 |
| All 692 field assertions | pass | pass |

Evidence retained in loop-shape-schema-experiment.py and loop-shape-schema-experiment.txt under the local performance evidence root. This is one diagnostic pair, not a qualified p95 comparison, and not a complete compiler build. Runtime dispatch distribution was not measured. The object and RSS changes are small relative to total workload, and OR-pattern grouping may preserve comparably many lowered checks. No production change is justified yet.

## Bounded next experiments

1. Use the existing opt-in file receipt profiler (SIMPLE_COMPILER_PHASE_PROFILE=1, SIMPLE_FILE_WORKER_BATCH=1) on the four source modules under a sealed, admitted compiler with exact producer/target/cache identity. Require positive singleton HIR and MIR source-path attribution, not inference from shared timestamps. Run only targeted object misses under equivalent prerequisite caches.
2. If shape schema is a measured bottleneck, compare unmodified and grouped mapping with interleaved fresh component builds and independent runtime dispatch cohorts. Preserve enum discriminants, every tuple, child legality, boolean slots and operator code mapping. Record compile p50/p95 and peak RSS, runtime p50/p95 and peak RSS separately. Do not admit simple source-size reduction as speed evidence.
3. If HIR freeze dominates, profile canonical encode, SHA verification/cache hit, decode, and exact checked byte comparison separately with the same module. Keep epoch invalidation, forged digest/codec refusal, transient-scope cache exclusion and fresh decoded ownership unchanged. Do not substitute a pointer identity or bypass verification.
4. If resource accounting dominates, measure valid and failed reservations separately and enforce all pre-growth logical charges with unchanged diagnostic precedence and snapshot identity. Keep subtraction and capacity checks, including extreme i64 input refusal; do not assume private counters cannot be invalid.

## Acceptance coverage

- Added loop_module_shape_schema_v1_spec.spl with fixed numeric schema expectations for each of the 173 tags. The native diagnostic independently executed the same field expectations; integrated modern SSpec execution remains deferred.
- Reuse loop_module_shape_owner_v1_spec.spl and loop_module_shape_projection_v1_spec.spl for shape legality, partial writes, reservations, identity and failure semantics.
- Reuse loop_resource_account_v1_spec.spl for exact capacity, negative and oversized requests, atomic refusal, resource snapshots and closed state.
- Reuse hir_snapshot_freeze_spec.spl for integrity, session invalidation, codec and ownership checks.
- Full qualification requires actual admitted component and compiler output parity, not just the source mapping or a bootstrap diagnostic.

No safety checks, cache identity, source production code or diagnostic behavior were changed in this investigation.
