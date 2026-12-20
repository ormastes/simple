# Ed25519 SFFI argument order and error conflation

Date: 2026-08-21

Status: VERIFICATION-PENDING (2026-12-05) — remaining legacy-caller migration tracked in todo 905

Severity: critical (valid signatures rejected in native lane; malformed bridge
inputs indistinguishable from cryptographically invalid signatures)

## Finding

The interpreter and every Simple declaration pass
`(message, public_key, signature)`, while the Rust native export previously
interpreted the first two arguments as `(public_key, message)`. The legacy ABI
also returned zero for malformed runtime values, invalid key/signature lengths,
and an authentic cryptographic rejection.

## Fix

- align the Rust native export with the established Simple/interpreter order;
- add `rt_ed25519_verify_checked`, returning `1` for valid, `0` for a validly
  formed but rejected signature, and `-1` for malformed bridge input;
- expose `ed25519_verify_native_checked -> Result<bool, text>`;
- cover the native order with an existing deterministic Ed25519 fixture.

## Remaining migration

Security-sensitive callers should move to the checked wrapper or the in-tree
pure-Simple Ed25519 verifier. RSA and ECDSA native wrappers need the same typed
error treatment before the entire signature SFFI family can be marked hardened.

## Update 2026-12-05 (lane sffi-crypto)

- RSA (PKCS1 SHA-256/512, PSS SHA-256/384/512) and ECDSA P-256 already have
  `*_checked` providers in the Rust runtime, interpreter and codegen table, and
  `signature_sffi.spl` lifts them to `Result<bool, text>`; the family is no
  longer Ed25519-only.
- Removed the unused legacy `ed25519_verify_rt` i64 wrapper (and its extern) from
  `src/lib/nogc_sync_mut/sffi/crypto.spl`; it collapsed malformed input into 0.
- New specs cover malformed-vs-rejected separation (see the SSH GCM record).
- Remaining: raw 0/1 `rt_ed25519_verify` callers in os/tls13 and sshd helpers
  (todo 905).
