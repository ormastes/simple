# The JWT claims parser read the fields of a nested object as claims of the token

**Status:** FIXED 2026-12-23 (P2, security). Found while repairing `jwt_middleware_ignores_expiry_nbf_and_alg_2026-12-23`.

`json_parse_object` (`src/lib/common/jwt/decode.spl`) ended a value without a leading quote at the first `,` or `}` and went on
inside the nested object. `get_claim` returned the first match, so `{"meta":{"a":1,"sub":"admin"},"sub":"alice"}` was `admin`.

## What it meant

The token must be signed, so an outsider could not use it. If the issuer copies an object that a user can fill (profile, metadata) into
the token before the real claims, that user could choose `sub`, `aud`, `iss` and, in the ID token check, `exp`. Seen on the old code with
right signatures, for each caller:

| caller | read wrongly |
|---|---|
| `verify_and_decode_jwt` | `sub`, `iss`, `aud`, header `alg`; a required `exp` was found in the nested object |
| `IdTokenValidator.validate_strict` | `sub`, `exp`, `aud`; a list of audiences was cut at its first `,` and refused |
| `verify_dpop_proof` | `htm`; the key was found by the text `"jwk":`, also inside another member |
| `parse_jwks_json` | every key field; the keys came from the first `[` of the document, whatever member it was |
| `OidcConfig.from_json` (own search, no caller of the parser) | `issuer`, `jwks_uri`, lists |
| `verify_policy_v1`, `ssod_server_v1` | header names and request fields, through the same parser |

## Released versions

Read in the tags, not run:

- v1.0.0-beta to v1.0.0-beta.13: same parser, used by the middleware and the ID token check.
- rc-1.0.0-rc.78 to rc.82: the same, and the key set and DPoP code as well.
- v0.6.1 to v0.9.6: another parser that cut at every `,` and dropped the quotes; there the text of a string was enough. The middleware
  is in v0.9.6, not in v0.6.1.

## Repaired

- No second parser: `json_parse_unique_object` uses the strict bounded parser of `std.common.json.value` (1 MiB, 64 levels). It refuses text
  that is not one valid object and a name that occurs twice in an object, at any depth.
- A name with a `\u` escape is refused, wherever it stands. The JSON parser decodes it, so without this rule `"\u0073ub"` would be `sub`.
  Ignoring it would be worse: a token whose `exp` is written that way would never expire. `\/` in a name is allowed.
- `json_parse_object` gives the members of that object only. All callers in the table use one of the two functions.
- The audience check of the ID token compares whole entries of the list. Before, it searched the text for `"name"`.
- `create_dpop_proof` wrote a header without its last brace (`}}` in a text literal becomes `}`), which the old parser did not notice.
  It writes a complete header now. A proof made by an older build is refused.
- The middleware says "JWT claims are not a JSON object with unique names" when the payload is refused.

## Repaired after that

- Claim types (RFC 7519, section 4.1): `iss`, `sub`, `jti` must be strings, `exp`, `nbf`, `iat` numbers, `aud` a string or a list of
  strings. `json_parse_claims` refuses the token otherwise; before, `"sub":null` was the user `null` and `"exp":"9999999999"` a time.
  Used by the middleware, the ID token check and DPoP.
- `IdTokenValidator.validate` refuses a token without `iss`, `sub`, `aud`, `exp` or `iat` (OpenID Connect Core 1.0, section 2). It does the
  same checks as `validate_strict` now, so it also honours `nbf` and accepts a list of audiences.
- `OidcDiscovery.discover` refuses a document whose `issuer` is missing or not identical to the issuer asked for (OpenID Connect
  Discovery 1.0, section 4.3). A last `/` of the issuer is left out of the address, as section 4.1 says.
- `nonce`, `azp`, `email` and `name` of an ID token must be strings too, and so must `alg` and `kid` of a token header. A key of a key set
  with a member of another type is left out. A NUL character in one of these texts is refused.
- `exp`, `nbf` and `iat` may have a fraction (RFC 7519, section 2). One function reads them all, `numeric_date_seconds`: `exp` is rounded
  down and `nbf` up, a sign, an exponent and more than 15 digits are refused. Before, 20 digits wrapped in the ID token check and in DPoP.
- The middleware accepts a list of audiences that holds the expected one (RFC 7519, section 4.1.3).
- `parse_i64_safe` of the ID token module skipped every character that is no digit (`-5` was 5). It had no caller left and is deleted.

## Open

- A negative `nbf` is refused.
- `IdTokenValidator.validate_claims` takes claims built by hand; there an expiry of 0 still means no expiry.
- `src/app/llm_caret/claude_full/bridge/jwtUtils.spl` has its own search for `exp`. It only plans when to refresh a token.

## Runs

Rust seed 21c05364c248, interpreter.

- `top_level_members_spec`: 1 of 10 cases passed on the old code, 11 of 11 now (one case added).
- `nested_claims_spec` (signed tokens, all callers): 0 of 5 on the old code, 5 of 5 now.
- `required_claims_spec`: 2 of 10 cases passed before the second repair, 9 of 18 before the third (review 73), 18 of 18 now.
  `discover` itself was not run against a server; its check is the function `OidcConfig.from_issuer_json`.
- The existing JWT, OIDC, middleware, sign-on server and end-to-end security specs pass.

rc.78, native build (LLVM, core-C bundle): a small program with `json_parse_object` and `parse_jwks_json` gives the same answers for a nested
object, a repeated name, a `\u` name and a second array of keys. The middleware, ID token and DPoP code were not compiled.
