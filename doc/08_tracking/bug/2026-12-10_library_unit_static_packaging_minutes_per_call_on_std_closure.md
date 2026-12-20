# Static unit packaging of a std closure takes minutes per call, warm cache included

- **Date:** 2026-12-10
- **Status:** OPEN
- **Severity:** Medium. Stage 3 packages 54 std units, and every packaging call pays this cost again.
- **Area:** `src/compiler/80.driver/driver_build/library_unit_static_v1.spl` (`library_unit_partition_and_archive_closure_v1`), `library_unit_iface_v1.spl`

## Measurement

The test drafts the 54 std manifests (`work/lib-split-std-manifests-20261210`) and points an application at `std-crypto`. Its closure has 5 units and 972 listed files; `std-crypto` has 107. The closure gets 108 rows. Every row shares one dummy object, so nothing is compiled; the test measures packaging only.

The run used the seed `bin/local/simple` (sha256 `c51f041049ac5486…`) with `MemoryMax=6G` and `MemorySwapMax=0`.

| step | wall |
|---|---|
| manifest closure + listed partition | 4.5 s |
| first call (cold): 1 unit archived plus 5 family archives | 206.6 s |
| second call (warm, unit reused, wasm32 families) | 257.3 s |

The cgroup `MemoryPeak` was 1.36 GB, page cache included.

## Defect

A warm call reuses the archive, yet it costs as much as a cold one. Every call rebuilds the interface (`library_unit_iface_build_resolved_v1`) for every library unit in the closure. Rows do not need to belong to a unit for this to happen, because the unit key depends on that unit's source digest. That rebuild reads and digests all 972 files on each call. This is the likely cost, but it has not been profiled: attaching a profiler is blocked on this host.

## Done when

A warm call on this closure costs well under the cold call; for example, source digests are memoised by file identity. The measurement must be repeated with the binary identity recorded.
