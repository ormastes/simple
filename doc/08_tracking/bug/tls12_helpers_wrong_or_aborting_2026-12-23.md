# TLS 1.2 helpers give wrong results or abort

**Status:** open. **Severity:** P2 for plain use, P1 for anyone enabling the
TLS 1.2 path. **Lane:** reproduced with the Rust seed (interpreter and JIT) in
a review; native not tested.

In `src/lib/nogc_sync_mut/tls/`:

- `hmac_sha384` returns a different digest from Python's `hmac` with SHA-384.
- `tls_prf_hex`, `compute_verify_data` and `build_sni_extension_hex` abort.

None of this is new. Servers should keep TLS in a proxy meanwhile.

**Fix:** RFC 4231 vectors for `hmac_sha384` and a TLS 1.2 PRF vector for the
hex path, then repair or delete the duplicates of `std.common.crypto`.
