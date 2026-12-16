# Registry client reports write/delete outcomes as status bools

- **Id:** registry_client_status_bools_to_result_2026-12-16
- **Severity:** P3
- **Status:** FIXED (2026-12-16)
- **Found by:** Fable review of the `app.package.registry` merge (2026-12-16)

## Symptom

Operations that can fail for several distinct reasons return a bare `bool`,
so callers cannot tell why they failed and the primitive_api ratchet
needs `@allow(primitive_api)` on each:

- `save_token`, `save_token_to` (`src/app/package.registry/auth.spl`): an invalid
  token, an unexpandable path, a failed mkdir and a failed atomic write all
  return `false`.
- `clear_cache` (`index.spl`): an unexpandable dir, a symlinked root, and a failed
  delete all return `false`.
- `pull` (`oci.spl`).
- `TrustStore.remove_trusted`, `TrustStore.revoke` (`trust.spl`).

## Fix direction

Return `Result<(), text>` with the failing reason, update callers and specs
(`durable_store_spec`, `registry_auth_security_spec`), and drop the
corresponding `@allow(primitive_api)` lines.

## Resolution (2026-12-16)

- Rebased onto `origin/release/1.0.0` after PR `#17801` (`Result<(), text>` API conversion) and completed remaining items required for closure:
  - Decoupled `src/app/package.registry/index.spl` and `oci.spl` from `app.io.mod` onto `std.io_runtime` / `std.nogc_sync_mut.io.*` (eliminates `E-SFFI-MUTEX-001`), handled non-directory cache paths in `clear_cache`, and validated empty inputs in `oci.pull`.
  - Switched `src/app/package.registry/trust.spl` to `std.nogc_sync_mut.io.time_ops`, extracted `_filter_out_signer` / `_contains_signer`, and assigned `self.trusted_signers` / `self.revocation_list` via local `var` so `TrustStore` executes cleanly in the interpreter.
  - Updated `test/01_unit/lib/nogc_sync_mut/package/durable_store_spec.spl` from `bool` to `Result<(), text>`, added Windows-safe env/temp helpers to `registry_auth_security_spec.spl`, bound `store.*` `me` calls to `val`s in `registry_client_status_result_spec.spl`, and added `test/01_unit/app/package/registry_client_result_status_spec.spl`.
- Verified at commit `4e98b44edec73503b62cb5c8a8beb1033830fc4f` with Stage-4 `rc-1.0.0-rc.71` (`SHA-256: 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`) SSpec (`4/4` ok, `SSPEC_EXIT=0`), `release_qualification_independent=true`.
