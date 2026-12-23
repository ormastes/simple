# Native-cache MIR fingerprint prerequisite is not yet representable

- **ID:** `native_cache_mir_fingerprint_prerequisite_blocked_2026-08-02`
- **Status:** open (reopened 2026-12-23: a Stage 2 native build with SIMPLE_NATIVE_PRELOWER_CACHE=1 writes no prelower entry, so no `mir_fingerprint=` line; see `doc/08_tracking/evidence/vpclean_l5_2026-12-23.md`)
- **Severity:** High (cache correctness prerequisite)

## Finding

The existing `serialize_mir_module` cannot safely seed cache metadata. It emits
only module name and functions, iterates `module.functions.values()` without a
canonical key order, and omits `statics`, `constants`, and `types`. Two modules
that generate different objects can therefore serialize identically, while one
module can serialize differently across dictionary iteration orders.

The native-object cache call site also writes `dependencies: []`. The available
SMF helper collects hashes only for top-level input paths, not each MIR module's
ordered direct imports, so copying it would falsely label incomplete dependency
data as authoritative.

## Safe implementation boundary

Before metadata can be added, implement a canonical MIR serializer that sorts
symbol keys and covers functions, statics, constants, types, signatures,
locals, blocks, instructions, terminators, and referenced symbol identities.
Separately derive direct imports per module and resolve each to its SHB interface
hash, sorting `(canonical module path, interface hash)` rows before hashing.

Only then persist optional `mir_fingerprint` and `dependency_interfaces` fields;
old cache files must default both to absent and global cache admission must remain
unchanged until parity tests prove the new keys complete.

## Measurement

Serialization overhead cannot be honestly measured until the complete serializer
exists. The current incomplete serializer is rejected as a benchmark target.
Cache-hit delta remains zero and correctness is unchanged.


## Triage 2026-09-13
Reconfirmed: BLOCKED, claimed and audited by pure_parser_close per this
record. Not this lane's claim to resolve. Left as-is, no code change
attempted.
## Triage 2026-09-13 (BUGFIX-12 shard 22)

Still BLOCKED, explicitly claimed/audited by another lane (`pure_parser_close`);
needs a full canonical MIR serializer, out of scope for a shard fix. No
change made. Leaving OPEN/BLOCKED.

## Addendum 2026-12-08 (lane goal-a2-v6)

- Synced doc status with 2026-11-11 implementation: `src/compiler/50.mir/mir_canonical_fingerprint.spl` (`mir_module_canonical_fingerprint_v1`) and the 3 `driver_native_prelower_record_v1` callers in `src/compiler/80.driver/driver_aot_native_output.spl` (`driver_native_prelower_mir_fingerprint_v1(ctx, name)`) are landed in source.
- Re-verified `test/01_unit/compiler/50.mir/mir_canonical_fingerprint_spec.spl` (`6/6` PASS in `--mode=interpreter` on ARM64 Linux).
- Status remains `fix-implemented-verification-pending` (`wait-verify`): native-build run showing `mir_fingerprint=` in the prelower store (and `dependency_interfaces` wiring) remains pending.
