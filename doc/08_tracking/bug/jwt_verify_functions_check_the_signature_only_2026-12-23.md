# jwt_verify_hs256 and its siblings accept an expired token and any alg

**Status:** OPEN (P1, security), found 2026-12-23 (review 73, N8). Header `alg` enforcement landed; `exp`/`nbf` claim policy pending owner decision.

`jwt_verify_hs256`, `jwt_verify_rs256`, `jwt_verify_es256` (`src/lib/common/jwt/sign.spl`) and `jwt_verify_eddsa` (`eddsa.spl`) check the
signature and give the payload back. They look neither at `alg` in the header nor at `exp` and `nbf`. `src/lib/common/jwt/mod.spl` exports
them next to the checked verifiers, and the name says "verify". The comment at `jwt_verify_hs256` does say that the claims are the caller's
work; the comments of the others do not.

## Callers

No caller in `src/`. In `test/`: `jwt_spec`, `helper_fn_match_return_repro_spec`, the fixtures `crypto_native_kat` and `jwt_eddsa_owner`.
All of them test the signature. The product paths use `verify_and_decode_jwt` or `verify_jwt_with_jwks` plus `IdTokenValidator`.
`src/os/crypto/jwt.spl` has functions of the same names; they refuse `alg` "none" and do not look at `exp` either. That directory is frozen.

## Repaired

`is_token_expired` (`src/lib/common/jwt/utilities.spl`) answered false for every token. It reads `exp` now: true from that second on, and
for a token or an `exp` that cannot be read; false for a token without `exp`. It had no caller. Case "reads exp, and calls a token it
cannot read expired" in `test/01_unit/lib/nogc_sync_mut/oidc/required_claims_spec.spl`.

- Header `alg` enforcement landed (`jwt_require_header_alg` in `src/lib/common/jwt/decode.spl`, called by `jwt_verify_hs256`, `jwt_verify_rs256`, `jwt_verify_es256`, and `jwt_verify_eddsa_v1`). Verified by `test/01_unit/lib/common/jwt_alg_enforcement_spec.spl` (0/2 -> 2/2), `jwt_spec.spl` (12/12), `jwt_rfc7519_kat_spec.spl` (8/8), and `helper_fn_match_return_repro_spec.spl` (6/6).

## To do

- Decide: check `exp` and `nbf` in these functions (note: RFC 7515 A.1 in `jwt_spec.spl` carries `exp: 1300819380`), or give them a name that says "signature" and keep the old names for a checked version.
- The other functions of `utilities.spl` are placeholders that answer "", [] or false ("implemented in facade"; no facade does it).
  Delete them or write them.
