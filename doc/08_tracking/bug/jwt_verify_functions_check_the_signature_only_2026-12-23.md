# jwt_verify_hs256 and its siblings accepted an expired token and any alg

**Status:** FIXED 2026-12-23 (P1, security), found 2026-12-23 (review 73, N8).

`jwt_verify_hs256`, `jwt_verify_rs256`, `jwt_verify_es256` (`src/lib/common/jwt/sign.spl`) and `jwt_verify_eddsa` (`eddsa.spl`) checked the
signature and gave the payload back. They looked neither at `alg` in the header nor at `exp` and `nbf`, and the name said "verify". Nothing in
`src/` called them.

## Repaired

- The names are `jwt_verify_signature_hs256`, `_rs256`, `_es256`, `_eddsa` and `_eddsa_v1`. They still check no claim; the name and the comment
  say so, and `required_claims_spec` pins it: an expired token passes them and is refused by the validators and the
  middleware. For a full check use `verify_jwt_with_jwks` with `IdTokenValidator`, or `verify_and_decode_jwt`. The old names are gone.
- A header whose `alg` is missing, no string, twice there or not the one of the function is refused (`jwt_require_header_alg`, PR #20096), and
  HS256 refuses an empty secret (PR #20102).
- A header with `crit` is refused (RFC 7515, section 4.1.11), here and in `verify_jwt_with_jwks`, the JWT middleware and `verify_dpop_proof`.
  All of them accepted it.

Changed together with it in `IdTokenValidator`: a token is refused from `exp` plus the skew on (it was accepted in that second); `azp` of
another client is refused with one audience too; another audience must be in `trusted_audiences`, which is empty by default (an empty entry
in it counts for nothing); `validate_claims` refuses an expiry of 0.

## Open

- `src/os/crypto/jwt.spl` has functions of the old names; they refuse `alg` "none" and do not look at `exp`. That directory is frozen.
- The other functions of `src/lib/common/jwt/utilities.spl` are placeholders that answer "", [] or false ("implemented in facade"; no facade
  does it).

## Runs

Rust seed 21c05364c248, interpreter. `header_rules_spec`: 1 of 3 with the new names and without the rules, 3 of 3 now. `required_claims_spec`: 18 of 22
without the rules, 24 of 24 now.
