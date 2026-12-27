# Signing through the runtime: untyped result, and no RSA in the C runtime

- Status: CLOSED (2026-12-27, `wave4k`). Typed `(i64, [u8])` unpacking fixed in `src/lib/common/crypto/signature_sffi.spl`; honest status-4 missing-provider descriptors added for `rt_rsa_sha256_sign_checked` / `rt_rsa_sha512_sign_checked` in core-C runtime (`src/runtime/runtime_crypto_sffi_v2_impl.h`, no C RSA signing code added); native fixed-byte RFC 8032 TEST 1 Ed25519, native deterministic RFC 6979 low-S JWT ES256, damaged-key + non-zero status refusals, and native missing-RSA `Err` verified in `test/02_integration/runtime/sffi_crypto_v2_c_runtime_spec.spl` (3/3 PASS).
- Severity: P1. **Do not build a native program on these functions until this is closed.**
- Found: 2026-12-24, release `e476f608be1`, while searching for functions without a
  declared return type (rc.78 reads the tuple or list such a function returns as a number).

## The functions

In `src/lib/common/crypto/signature_sffi.spl`:
`_rsa_sha256_sign_raw_checked`, `_rsa_sha512_sign_raw_checked`,
`_ed25519_sign_raw_checked`, `_ecdsa_p256_sign_raw_checked`.

1. They return the runtime's list `[status, signature]` and declare no return type.
   The externs behind them are declared as `[u8]?`, which is not what comes back.
   `_checked_sign_result` takes the list without a type and reads `raw[0]` and `raw[1]`.
   The interpreter does this rightly. Whether native code does is not known.
2. `rt_rsa_sha256_sign_checked` and `rt_rsa_sha512_sign_checked` exist only in the Rust
   runtime (`src/compiler_rust/runtime/src/value/sffi/signature.rs`), not in the C
   runtime (`src/runtime`) that native programs use. The C runtime has Ed25519 and
   ECDSA P-256. What a native program does at the RSA call is not known.

## Who uses them

| user | function | algorithm |
|---|---|---|
| package signing, `src/app/package.registry/signing.spl` | `ed25519_sign_pkcs8_checked` | Ed25519 |
| JWT ES256, `common/jwt/sign.spl` through `os/crypto/ecdsa_p256.spl` | `ecdsa_p256_sign_checked` | ECDSA P-256 |
| JWT RS256, `common/jwt/sign.spl` through `os/crypto/rsa.spl` | `rsa_sha256_sign_checked`, then a pure Simple fallback | RSA SHA-256 |
| TLS 1.3 server in simple-os, `tls13/server_builders.spl` | `ed25519_sign_pkcs8_checked`, `ecdsa_p256_sign_checked` | Ed25519, ECDSA P-256 |

Not affected: ssod and JWT EdDSA, which sign with `pure_ed25519_sign`, and the SSH server
of simple-os, which does the same.

## To close it

- The four functions return `(i64, [u8])`; the list of the runtime is taken apart in one
  unsafe place.
- A native test with fixed keys compares the bytes: ECDSA through JWT ES256 (the C runtime
  signs after RFC 6979, so the bytes are fixed) and Ed25519 through its function.
- The same test covers the refusal: with a damaged key, and for each status other than 0,
  the caller gets an `Err`, never a signature, and no JWT is made.
- RSA in a native program: a signature that is right, or an error that says that the
  function is missing. Never an empty signature. No C code is added for RSA.
