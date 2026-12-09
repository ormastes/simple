# SSOD EdDSA algorithm owner isolation

The SSOD producer advertises EdDSA and has no requirement to import the
generic RSA/ECDSA signing implementation. At baseline `6d1cb606891`,
`std.common.jwt.sign` imports the OS RSA owner even for its EdDSA call.
The prior SSOD native closure reached the inherited unresolved RSA
key-length shortcut; the separate RSA correction has only a partial
native diagnostic and is not merged. It is not substituted here.

Move the existing Ed25519 sign/low-level verification bodies to
`std.common.jwt.eddsa`. Existing `sign.jwt_sign_eddsa` and
`sign.jwt_verify_eddsa` signatures remain compatibility forwarding APIs.
The signing bytes, header, payload and signature encoding are unchanged;
the exact original byte loop has a shared owner in JWT encode. SSOD
issuance selects the dedicated signer.

Move the existing generic compact framing, protected-header algorithm
allowlist and remote-key-URL refusal, trusted JWKS parsing/selection,
per-entry metadata policy and error handling to
`std.common.jwt.verify_policy_v1`. It calls the selected signature-owner
function. General verification continues to dispatch EdDSA, ES256 and RS256
through its original owners; the EdDSA signature check is shared with the
new fixed-allowlist `verify_jwt_eddsa_with_jwks_v1`. That function enforces the fixed EdDSA algorithm, signature and trusted
key selection policy only, using the inherited shallow, noncanonical
compact/header parser. It is a potential component of the separate SSOD
ingress draft, which must still enforce strict typed header and claim
parsing, purpose/audience/issuer checks and session admission; neither
helper is itself session authority. The raw
legacy `jwt_verify_eddsa` helper is not a strict header-aware admission
operation and must not be used for that role. Preserve its existing
signature-only behavior, rather than silently changing its public contract.
No new cryptography, new trust source, alternative verifier, or RSA stub.

A focused native diagnostic identified an inherited raw-helper issue: untyped
compact.split(".") segment access by .get(0..1) changed the signed
input bytes. The same actual RFC public key verified the typed indexed
segments, and the signature segment bytes agreed. Use the existing typed
split_token owner and index the three validated segments in the raw
helper. The intended exact compact framing, error strings and verification
policy remain unchanged; this is not a new strict-header requirement.

## Native acceptance

`test/fixtures/security/jwt_eddsa_owner/main.spl` directly imports the
isolated EdDSA owner. It uses the existing public RFC 8032 TEST 1 seed and
public key already present in `test/01_unit/lib/crypto/jwt_rfc7519_kat_spec.spl`.
The exact header is `{"alg":"EdDSA","typ":"JWT","kid":"fixture"}`; exact
payload is `{"sub":"fixture"}`. Independent OpenSSL 3.5.5 Ed25519 signs
the base64url header + dot + base64url payload bytes using that existing
public test seed in the standard Ed25519 PKCS#8 container. The fixture
pins the full compact result, not only the result length or a self-roundtrip.
It tests strict algorithm denial (none/RS256/ES256/HS256), unmatched kid,
remote key URL, incompatible key metadata, bad seed length, byte-identical
compact known answer, strict and raw roundtrip, and tampered payload denial.
The independent comparator is fixture-only.

The existing generic verification/SSOD and JWT tests remain required for
the compatibility API, including other algorithm families. Public function
calls remain source compatible; verify additive pack/API changes through
the Carbon version and build plan, check compiler/lib/MCP/LSP diagnostics,
and record native producer scope precisely. The raw compatibility helper must also reject wrong key length, wrong
segment count, wrong signature length and tampered payload under its
existing error contract. No hosted ingress qualification is claimed.
