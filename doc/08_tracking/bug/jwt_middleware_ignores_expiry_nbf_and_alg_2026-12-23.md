# The JWT middleware accepted expired tokens, ignored `nbf` and did not read `alg`

**Status:** FIXED 2026-12-23 (P2, security). Found in review67.

`src/lib/nogc_sync_mut/web_framework/auth_middleware.spl` has a simple function, `jwt_auth_middleware`, and a configurable
one, `jwt_auth_middleware_v2` (`verify_and_decode_jwt`). The signature was always compared, so nobody could make a token
without the secret. A token that the server had signed was accepted in these cases:

| case | simple | v2 |
|---|---|---|
| `exp` in the past | accepted | refused |
| `exp` is the present second (RFC 7519 4.1.4: "on or after") | accepted | accepted |
| `nbf` in the future (RFC 7519 4.1.5) | accepted | accepted |
| `exp` is text or `null` | accepted | refused |
| `exp` is an empty text, or 20 digits (does not fit an i64) | accepted | accepted |
| header `alg` is `none`, `RS256`, missing, ... with an HS256 signature | accepted | accepted |

An empty secret was refused before this change already (#19963).

No caller of either function in `src` or `examples`: `src/app/portal/middleware/portal_auth.spl` imports the simple one and
does not call it. They are public API of three tiers.

## Repaired

- The simple function now calls v2 with HS256 and no required claims, so both make the same checks.
- `alg` must be exactly `HS256`; it is checked before the signature.
- `exp` is refused from its own second on, `nbf` is accepted from its own second on, without leeway. Every `exp` and `nbf` in the
  token is checked; a repeated one is refused by the parser (other row). A value that is not 1 to 15 digits is refused. RFC 7519 allows a fraction of a second; it is
  refused here (v2 refused it before for `exp`).
- A token without `exp` is still accepted, unless the caller names `exp` in `required_claims`. The documentation of both
  functions says so.

`extract_json_field` had no other user and is removed, also from the three export lists above this tier.

## Open

- The claims parser also read the fields of nested objects: own row, `jwt_claims_parser_reads_nested_objects_2026-12-23`.
- No leeway for clocks that differ between issuer and server.

## Runs

Rust seed 21c05364c248, interpreter.

- `auth_token_strict_base64url_spec`: 14 of 19 cases passed on the old code, the 5 failures are the rows of the table above; 19 of 19 now.
- `jwt_time_and_alg_spec` (the same checks through the gc_async_mut tier): 2 of 2.

Not run: a compiled program. A native build of a small probe was stopped after 12 minutes, before it was linked.
