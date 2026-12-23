# The JWT claims parser reads the fields of a nested object as claims of the token

**Status:** OPEN (P2, security). Found 2026-12-23 while repairing `jwt_middleware_ignores_expiry_nbf_and_alg_2026-12-23`.

`json_parse_object` (`src/lib/common/jwt/decode.spl`) says that it returns nested values as their raw text. It does not: a value
without a leading quote ends at the first `,` or `}`, and the scan goes on inside the nested object. `get_claim` returns the first match.

```
{"meta":{"a":1,"sub":"admin","exp":9999999999},"sub":"alice","exp":1}
get_claim(json_parse_object(..), "sub")  ->  admin        (expected alice)
get_claim(json_parse_object(..), "exp")  ->  9999999999   (expected 1)
```

Seen with the Rust seed 21c05364c248 (interpreter).

## What it means

The token must be signed, so an outsider cannot use it. It matters when the issuer copies an object that a user can fill
(profile, metadata) into the token before `sub`: the middleware then takes the user's `sub`. The same holds for `iss` and `aud`.
`exp` and `nbf` are safe in the middleware: every one that the parser finds is checked, so a nested one can only refuse a token.
`verify_policy_v1.spl` and `jwks.spl` use the same parser; its "shallow" contract is written down in the first of them.

Not repaired with the other row: the parser is shared by the JWT and JWKS code, and that needs its own tests.

## To do

A failing case with the token above. Then keep a nested value as raw text (count `{`, `[` and skip strings with their escapes, which
the parser does not know either), and decide whether a repeated `sub`, `iss` or `aud` is refused.
