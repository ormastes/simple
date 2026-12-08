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
