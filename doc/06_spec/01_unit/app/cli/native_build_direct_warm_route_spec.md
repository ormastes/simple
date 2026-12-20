# Ordinary direct native-build warm artifact lifecycle

Executable unit source:
`test/01_unit/app/cli/native_build_direct_warm_route_spec.spl`.

## Narrow route contract

The normal unified CLI's existing small-closure policy continues to select a
direct in-process compile rather than launching coordinator/shard children.
Only ordinary explicit source, entry, entry-closure and output requests with
supported flags may use the added warm lifecycle. Clean, specialized output,
refresh, worker/shard/group, competing candidate and other noneligible
requests retain the original direct route. Strict no-stub mode also retains
that route until there is an equivalent structured direct verdict to the
coordinator's child-log rejection policy.

The owner uses the full CLI's already-published source authority, the exact
invoking producer, normalized cache admission and the existing policy
handoff. It does not acquire a second SCV generation or use global
preclosure state. A hit revalidates the current admitted generation and
restores the exact output. A miss invokes the actual in-process compiler
with the same policy collection and a local candidate path. Only the real
successful compiler verdict, regular nonempty output and unchanged source
authority admit receipt publication. All owned environment values and the
cache admission plan are restored before returning or falling back.

The executable unit verifies ordinary positive argument shape, special
negative requests and the distinct coordinator/direct lifecycle routing.
The separate Windows integration fixture must establish actual native
behavior. No runtime test-pass claim is made here.

## Opt-in performance attribution

With the existing `SIMPLE_BUILD_TRACE=1` trace facade enabled, the direct
owner emits monotonic `coordinator:span` records (PID, start_ms, end_ms) for
cache admission/apply/restore, producer binding, source-authority opening,
environment bind/restore, policy, cache lease acquire/release, lookup/restore,
actual in-process compilation, and receipt finish. A hit has no compile or
receipt-finish span. A refused or failed operation still closes its attempted
span where that operation returned normally.

The shared receipt finish owner emits nested `warm_finish_*` intervals for
runtime/profile validation, candidate read, source validation, object/runtime
input hashing and output digest, artifact admission/copy/verification,
receipt write, disk-bound enforcement, and cleanup. Only attempted nested
phases appear. Bounded scalar records report existing source/object/input
counts, output bytes (-1 if size was not read), copy verdict, removed-file
count, receipt promotion verdict and deltas of existing read/hash counters.
No additional scan, hash, stat or default-path trace interpolation is added.

Compare absolute intervals by PID; do not add nested intervals to their
enclosing direct receipt-finish duration. This source contract and actual
five-edit native timing attribution are **NOT_RUN** for this candidate.
