# Accepted nonfunctional requirements

The user selected the objectives in sections 16–17 of the complete supplied
plan. Each claimed target suite aims for Simple/comparator geometric mean
at most 0.90, with confidence for each claimed row. Counter overhead objective
is at most 2%. Persistent native cache hits require zero frontend/codegen jobs.
Compiler jobs, code, metadata and retired generations need explicit bounds.

For a time/memory tradeoff, both p95 time and peak RSS must be measured on the
same identity/workload; their candidate/baseline ratios must sum below 2 beyond
noise and satisfy each hard limit. The first helper slice has no retained
production measurement cohort and cannot claim this acceptance gate passed.

Sorted disjoint relocation inventories have an O(S + R log S), constant-index-
storage design objective. Unsorted/overlapping/mixed inventories retain O(R*S)
fallback. Eliminating a JIT temporary list is a source-level change whose actual
allocation and elapsed-time effect requires measurement.
