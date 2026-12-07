<!-- codex-design -->
# Native module cache invalidation

This executable specification defines the promoted per-module native cache
witness contract. A complete witness is authoritative; the closure fingerprint
is comparison metadata only.

## Primary flow

1. Construct the unchanged module witness from stable module, MIR, direct
   interface, resolution, referenced-layout, provider, compiler, target, and
   option identities.
2. Apply exactly one mutation.
3. Re-authenticate the cached object identity.
4. Require a hit only for unchanged facts, dependency body-only changes, or an
   unrelated sibling change.
5. Require a miss for signature/layout/resolution/provider/config changes and
   missing, corrupt, mismatched, or legacy witnesses.

The executable source is
`test/03_system/app/compiler/feature/native_module_cache_invalidation_spec.spl`.
It exercises the production dependency, resolution, layout, configuration, and
witness primitives and structurally guards the native driver's stable root,
exact-match gate, and decision receipt.

## Acceptance thresholds

Acceptance requires zero stale acceptance over 1,000 representative
cross-revision actions, at least 99% warm object hits, witness cost
below 5% of warm wall time, and a bounded receipt containing compiler, target,
mode, manifest, schema, decisions, timing, and max RSS.

## Traceability

- REQ-001 and REQ-007: deterministic production facts and mutation cases.
- REQ-002, REQ-005, REQ-006, and REQ-008: fail-closed comparisons plus the
  structural native-driver admission gate.
- REQ-003 and REQ-004: stable cross-revision root, complete-witness authority,
  closure-comparison-only receipt, and canonical ordering.


## Module-local frozen storage witness

The storage projection registry SSpec exercises the production digest owner with
the same module and MIR facts in two different frozen batches, known zero-site
modules, registration order, malformed rows, and a relevant layout-column
change. It checks both ordinary and post-MIR leaf configuration framing. The
native driver trace `native-module-storage-config-trace-v1` reports the actual
per-module storage digest and selected witness configuration fingerprint, rather
than the batch package configuration.

The existing shell invalidation fixture has ordinary leaf/dependent functions,
not typed storage projection evidence. Neither a live native object-cache hit
across differing batch memberships nor a miss after the relevant layout change
has yet been demonstrated by that fixture. Qualification requires a rebuilt
producer and a typed-storage fixture with independently verified object and
capsule receipts for both cases; the registry contract is not a substitute for
that execution evidence.
