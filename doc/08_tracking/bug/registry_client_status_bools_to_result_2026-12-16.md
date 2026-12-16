# Registry client reports write/delete outcomes as status bools

- **Id:** registry_client_status_bools_to_result_2026-12-16
- **Severity:** P3
- **Status:** open (filed, not fixed)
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
