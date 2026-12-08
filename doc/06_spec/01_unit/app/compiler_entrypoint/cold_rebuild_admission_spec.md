# Target 6 cold graph rebuild admission

The executable scenario is
`test/01_unit/app/compiler_entrypoint/cold_rebuild_admission_spec.spl`.

1. Publish a schema-valid synthetic one-module V2 graph for SCV revision A.
2. Present revision B. Warm admission requires an explicit graph rebuild;
   explicit cold admission enters a pending state.
3. Read `CURRENT` again. It still names the prior complete graph, so a failed
   or interrupted cold build cannot replace it with a binding-only record.
4. Present unchanged revision A. The same graph remains bound.

This is policy and pointer-preservation evidence. A complete Target 6 pass
still needs typed graph publication after successful compilation and the
production performance matrix.

The no-stub native fixture
`test/fixtures/compiler/target6_cold_graph_admission_native_probe.spl`
also exercises the production entrypoint in a one-source Git worktree. It
passes seed, stale warm refusal, and explicit cold admission against the same
cache. The cold step verifies the new frozen source, empty warm compatibility
markers, an unchanged prior graph pointer, and clearing of pending authority
when a later warm retry fails.

The child-side scenario validates the exact inherited package index digest and compatibility markers without republishing CURRENT. A wrong digest or producer and missing rebuild marker fail closed. Explicit pending cold rebuild is accepted only for the validated stale-graph transition with empty active binding and compatibility markers; pending without cold authorization is refused.

The inherited-binding scenarios read the parent's generation from its
content-addressed `{digest}.index` file, never from `CURRENT`. After a
concurrent publish re-points `CURRENT` to a different graph, a worker
carrying the parent's digest still admits, and its compatibility markers are
judged against the parent's generation, not CURRENT's. A malformed or empty
digest, bytes that do not hash to the digest, and a deleted snapshot each fail
closed with `inherited-package-index-snapshot-unavailable:<reason>`, and
`CURRENT` is left untouched.

The pending cold-rebuild scenarios close the same race for a parent that
admitted `cold-rebuild-pending`. Its admission pins the stale graph it judged
in `SIMPLE_PACKAGE_INDEX_PENDING_BASE_DIGEST`, and the worker re-judges the
pending transition against that content-addressed generation. After a
concurrent publish re-points `CURRENT` to a complete graph that already binds
the new revision, the in-flight worker still admits. A missing or malformed
pin, a deleted pinned snapshot, a pin naming a generation that binds the new
revision or an entry-less binding generation, a pin leaked into a bound
(`pending=0`) worker, and a missing rebuild marker all fail closed; none falls
back to `CURRENT` or fresh admission.
