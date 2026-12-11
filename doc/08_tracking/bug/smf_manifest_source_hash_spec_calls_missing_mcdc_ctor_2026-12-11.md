# smf_manifest_source_hash_verification_spec calls nonexistent `smf_manifest_entry_new_with_iface_and_mcdc` (2026-12-11)

**Status:** fixed 2026-12-12 (spec-only; no product change). **Severity:** P3. **Area:** compiler / SMF manifest tests.

## Observation

`test/01_unit/compiler/cache/smf_manifest_source_hash_verification_spec.spl:56,111`
imports and calls `smf_manifest_entry_new_with_iface_and_mcdc`. No such function
exists in `src/`. `src/compiler/80.driver/watcher/smf_manifest.spl` has only
`smf_manifest_entry_new`, `smf_manifest_entry_new_with_iface` (private) and
`smf_manifest_entry_new_with_identity`. `git log -S` finds no definition in history.
At tip `fd1e1692036` the spec passes 6 of 7. The one failure, "round trips a dynamic policy in the current manifest schema", stops at line 111 with `function not found`. PR #16067 noted this in prose but filed no record.

## Unblock

Point the spec at `smf_manifest_entry_new_with_identity`, or delete the MCDC
example if MCDC rows are not a manifest feature. Do not add a constructor just
to satisfy the spec.

## Resolution (2026-12-12)

MC/DC policy is not a manifest feature: `SmfManifestEntry` has no
`mcdc_policy` field, the SDN row schema carries none, and `git log -S
mcdc_policy` on `smf_manifest.spl` finds no history of one. No constructor was
added. The example "round trips a dynamic policy" was replaced by "round trips
identity fields in the current manifest schema", which builds the row with the
real `smf_manifest_entry_new_with_identity` and asserts, after
`smf_manifest_to_sdn` -> `smf_manifest_from_sdn`, the current version,
`source_hash`, `iface_digest`, `abi_digest`, `provided_ifaces` and
`required_ifaces`. The describe block is renamed "SMF manifest identity
transport"; the two legacy-rejection examples are unchanged.

Rust seed `bin/local/simple test`: before 6/7 (1 `function not found`), after 7/7.
Close evidence: reproducer
`test/01_unit/compiler/cache/smf_manifest_source_hash_verification_spec.spl`
(7/7), prevention `test/01_unit/compiler/driver/smf_manifest_gate_spec.spl`
(8/8, exercises the identity constructor and the row gate).
