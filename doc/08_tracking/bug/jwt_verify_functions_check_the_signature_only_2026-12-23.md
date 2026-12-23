# jwt_verify_hs256 and its siblings accept an expired token and any alg

**Status:** OPEN (P1, security), found 2026-12-23 (review 73, N8).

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

## To do

- Refuse a header whose `alg` is not the one of the function.
- Decide: check `exp` and `nbf` in these functions, or give them a name that says "signature" and keep the old names for a checked version.
- The other functions of `utilities.spl` are placeholders that answer "", [] or false ("implemented in facade"; no facade does it).
  Delete them or write them.
