# TLS 1.2 helpers give wrong results or abort

**Status:** fixed 2026-12-23 (seed evidence). **Severity was:** P2 for plain use, P1 for anyone enabling the
TLS 1.2 path. **Lane:** reproduced with the Rust seed (interpreter and JIT) in
a review; native not tested.

In `src/lib/nogc_sync_mut/tls/`:

- `hmac_sha384` returns a different digest from Python's `hmac` with SHA-384.
- `tls_prf_hex`, `compute_verify_data` and `build_sni_extension_hex` abort.

None of this is new. Servers should keep TLS in a proxy meanwhile.

**Causes and fix:** the module had its own SHA-384 that rotated with an
arithmetic shift and carried wrong H0 and H7 constants; it now calls
`std.common.crypto.sha512`. `to_bytes`, `starts_with`, `contains` and
`char_at` indexed text as a byte list, which yields text, not numbers. Both
HMACs left a hashed long key unpadded. Vectors (FIPS 180-4, RFC 4231, TLS 1.2
PRF): `test/01_unit/lib/nogc_sync_mut/tls/tls12_key_derivation_spec.spl`.

**Still true:** `tls_prf` is SHA-256 only, and the server side offers one suite,
RSA key exchange with AES-128-GCM, which has no forward secrecy. That
server (`src/lib/nogc_async_mut/io/tls_handshake.spl`, step 7) now takes a
random pre-master secret when RSA decryption fails (RFC 5246 7.4.7.1); see
`rsa_decrypt_stub_returns_empty_text_2026-12-23.md`. Keep TLS in a proxy.
`std.common.crypto.tls12_prf` has both PRFs; delegating to it would remove this
copy.
