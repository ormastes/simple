# smf_manifest_source_hash_verification_spec calls nonexistent `smf_manifest_entry_new_with_iface_and_mcdc` (2026-12-11)

**Status:** open, pre-existing. **Severity:** P3. **Area:** compiler / SMF manifest tests.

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
