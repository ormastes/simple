# Native: SHA-1 updates and JWT signing hash wrong words from untyped byte lists

**Status:** CLOSED (P1)
**Date:** 2026-12-23

`xs.push(ys.get(i))` stores what `get` returns, and that is `T?`. With a declared element type lowering unwraps it. With `list`,
`List` or a bare `[]` it does not: the byte list then holds an option or a tagged word, and the digest over it is wrong. The
interpreter keeps the plain number, so every interpreted spec stayed green.

Native program built by rc.78, before the repair:

| Call | Result |
| --- | --- |
| `sha1_tuple_update` in two parts | wrong digest, no message |
| `sha1_x4` | SIGSEGV |
| module `sha256_simd` | build refused: unresolved method call `get` |

After it all 18 checks of `test/fixtures/compiler/crypto_native_kat/main.spl` pass in a program built by rc.78.
`crypto_native_kat_spec.spl` builds and runs that program. It takes the compiler from `SIMPLE_TEST_BINARY`, else the binary that
runs the spec. It fails, with the reason, when that is the bootstrap seed or when the build fails.

## Repair

- `sha1.spl`, `sha256_simd.spl`: byte lists, blocks and digests are `[i64]`, vector lists are `[Vec4i]`, elements are read by index.
- `jwt/sign.spl`: its own copy of SHA-256 and HMAC is gone. It uses `std.common.crypto.hmac` and the shared constant-time compare.
- The same line in the buffer modules (three tiers), `dns/resolve`, `web_ui/command` and the JS engine reads by index now.

`[i]` stops when `i` is out of range, `get(i)` gave nil. Every changed place has its bound check in the lines before.

## Not changed

- Typed receivers, which are unwrapped (E-MIR warning only): `compress/typed/{lz4,lzma2,deflate}_typed`.
- `get` of a class that returns `T` itself: `table.spl`, `tensor_ops`, `prefilter`, `bytes/span`, `core/collections`.
- `src/os/crypto` (jwt, cose, cshake, bip39, hmac_ripemd160): the source is in the simple-os repository and frozen here. The same
  lines exist there and need the same change.
- `list` parameters that remain in `src/lib/common/crypto`: `tls12_prf` (9 functions), `rsa_pkcs1` (14), `ml_dsa` (47),
  `ml_dsa_ntt` (18), `ml_dsa_sample` (39), and some in `types`, `purpose_release_stream` and `jwt/encode`. They need the lowering of `native_list_element_untagged_twice_2026-12-23`.
- `tls12_prf._prf_list_to_u8` and `purpose_release_stream._octet_list_to_u8` take a `list`. Their elements were untagged twice
  until `native_list_element_untagged_twice_2026-12-23`; they are right only when built by a compiler with that repair.

## Follow-up

- The native known-answer program also covers SHA-1 and SHA-256 at 55, 56, 63, 64 and 119 bytes, bytes from 0x80, changed header,
  payload and signature, RFC 4231 cases 2 and 3, and RFC 7515 A.1.
- `web_framework/auth_middleware.spl` compared the JWT signature with `!=`; both places use `constant_time_compare` now. It reads all
  bytes of texts of equal length and refuses texts of different length.
