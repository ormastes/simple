# Fresh bootstrap ladder cache continuation

Source: `test/01_unit/scripts/phase_ladder_fresh_cache_restore_spec.spl`.
Requirement: `REQ-PHASE-LADDER-FRESH-CACHE-001`.

The source-contract specification checks that fresh runs restore only their exact
same-run predecessor cache, while non-fresh runs may resolve previously proven
handoffs. Cache publication must be quiescent, safe, and within the workflow's
12 GiB bound.

On Windows, the climb step defaults `SIMPLE_RT_OBJ_CACHE_DIR` to the retained
rung cache's `runtime-objects-v1` subtree, preserving a caller's explicit root.
This keeps compatible runtime C objects available to later rungs. Existing
compiler and toolchain identity, dependency validation, and runtime object
cache size enforcement still apply. The workflow's aggregate cache bound is
unchanged. The spec checks the real workflow and its cache publication path.

This is a source-contract manual, not a claim of hosted cache execution or a
measured warm-build improvement. The native cache behavior is covered separately
by `runtime_object_cache_windows_gnu_spec.spl` and
`windows_runtime_cache_batch_perf_spec.spl`.

Windows projects its workflow-owned runtime cache after restore and before
save. Regular objects named by SHA-256, their compile-key indexes, and direct
dependency manifests survive. The runtime compiler rechecks dependency and
object digests when consuming these rows. Each runner rebuilds its toolchain
stat memos, bundle metadata, staged entry objects, and archives locally.

The projection fixture changes a header while preserving file size and
timestamp, then checks that only rows subject to content validation survive.

A successful Windows rung with complete essentials evidence projects its
runtime cache before diagnostic upload. Missing or failed essentials defer
projection until after diagnostic retention. An early projection failure
blocks cache publication. The projection receipt records retained regular
file paths and logical bytes. Before and removed bytes use the supervised
endpoint only when the climb selected the exact workflow-owned runtime root.

Historical Windows source pins may predate either helper. The workflow
probes the pinned checkout before restoring its cache. Missing measurement
schema v2 or early projection support selects the plain ladder entry and the
compiler's default runtime cache. The receipt records unavailable telemetry
and the actual source SHA. A restored portable runtime subtree is excluded
from diagnostic upload and prevents incremental cache publication on this
path. Legacy caches without this subtree retain their ordinary save policy.

Windows reserves the last 20 minutes of its 340-minute job for evidence and
cache retention. A deadline-capable pinned supervisor receives the remaining
monotonic time. A timeout stays a failed rung with exit 124. After diagnostic
upload, only a quiescent Windows Job timeout with a self-hosted phase cache
manifest and no seed attempt can enter the cache save path. Runner-local
runtime metadata, leases, locks, queues and incomplete files are removed
before the existing size gate. Restored rows still require the native cache
owner's validation. A failed Windows climb cannot publish a phase handoff.
Older pinned helpers retain their existing build path and deadline evidence
is unavailable for them.
