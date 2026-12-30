# The OAuth modules gave constant random values and tokens that no server issued

**Status:** FIXED (P1, verified 2026-12-27 wave1a-vp-verify)

`std.oauth` in all four library families. No code in this repository used them.
A program that did must be rebuilt, and its sessions renewed.

| What | Before | Now |
|---|---|---|
| `random_int`, and with it the state, the PKCE verifier and `generate_random_string` | always 0, so "AAAA..." in the interpreter: `string.length(x)` of the legacy `import string` gave 71 for "abcd", and the loop moved the random digits out of the number | from the checked entropy source, each value equally probable; no entropy is an error |
| `generate_code_challenge` | hexadecimal, of a SHA-256 of its own over a wrong length | S256 of RFC 7636, tested with the example of its appendix B |
| `verify_state("", "")` | no check for an empty expected state; in the interpreter it stopped with an error | false: without an expected state no callback is right; compared in constant time |
| `exchange_code_for_token`, `exchange_code_with_pkce`, `get_client_credentials_token`, `refresh_access_token`, `refresh_token_with_scopes` | `Ok` with an invented token, for any code | `Err`: this module sends nothing, build the body and send it |
| `revoke_access_token`, `revoke_refresh_token` | the body of the request, as if it were done | `Err`, use `build_revocation_request` |
| `parse_introspection_response` | called a function that did not exist | active only for the JSON value `true` |
| `validate_access_token`, `validate_auth_code` | true for every text of 20 characters | removed: only the server knows, ask it with an introspection request |

Twelve exported names are gone: nine that had no function, the invented token and the
two checks above.
The three copies are one source in `nogc_sync_mut`; the other families forward.

`oauth_flow_spec.spl` checks every generator through every family.

## Open

- The cause, `legacy_import_string_namespace_dict_ignores_source_content_2026-08-11.md`:
  no other module takes a length or a character through this namespace.
- There is still no function that sends a token request. `std.oauth2` does so for
  the client credentials of the Microsoft endpoint.
