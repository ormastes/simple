# SSOD EdDSA algorithm owner isolation

The SSOD producer advertises EdDSA and has no requirement to import the
generic RSA/ECDSA signing implementation. At baseline `6d1cb606891`,
`std.common.jwt.sign` imports the OS RSA owner even for its EdDSA call.
The prior SSOD native closure reached the inherited unresolved RSA
key-length shortcut; the separate RSA correction has only a partial
native diagnostic and is not merged. It is not substituted here.

Move the existing Ed25519 sign/low-level verification bodies to
`std.common.jwt.eddsa`. Existing `sign.jwt_sign_eddsa` and
`sign.jwt_verify_signature_eddsa` signatures remain compatibility forwarding APIs.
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
`jwt_verify_signature_eddsa` helper (`jwt_verify_eddsa` until 2026-12-23) checks
the signature and refuses a header with another `alg` or with `crit`. It is not
a strict header-aware admission operation and must not be used for that role.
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

## Native evidence and reviewed rebase

Admitted Stage2 producer SHA-256
`11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`;
all three bounded runs used explicit `core-c-bootstrap`, 19-module entry
closure, two workers, isolated tmpfs source/cache/output, native counterpart
header and tracked alias roots. No Rust runtime owner or RSA stub was used.

| Exact source | Build | Actual fixture result |
|---|---|---|
| `9d07875efd3204ba53a6b530132545232eee533f` | Exit 0, 236s | Exit 17, 0.58s, peak RSS 24,652 KiB. Algorithm/key/seed controls and exact independent token passed; strict payload guard passed; raw roundtrip failed. |
| `fcba3c7c049708a5dd55f339a70c87c6f69b3edb` | Exit 0, 201s | Exit 17, 0.93s, peak RSS 43,084 KiB. Added strict/tampered and direct literal RFC public-key verification passed. Legacy segment path input length 29 bytes, does not match exact signing input; signature bytes 64, match. Raw error: EdDSA signature verification failed. |
| `f5498989d9074df5dac6dc0a1c06dd2c70c67d10` | Exit 0, 206s | Exit 0, 1.08s, peak RSS 50,764 KiB. Every fixture assertion passed, including all strict controls, exact independent token, strict/indexed/direct verification, raw roundtrip and four raw malformed/tampered denials. Legacy diagnostic still reproduces incorrect signed-input bytes; corrected raw helper no longer uses that path. |

Cycle-three probe SHA-256
`5e1d959243ac4eb4f362bb5c222d931e0c80af7fa1d8ca9c3b1ff0b9eade005e`,
build log SHA-256
`d3c86c16e05f4ae3ab58c39d527da0a405a8acb85274263cefd130b01b5be36d`.
Observed 2026-12-09 19:08:32–19:11:58 KST; minimum root/tmpfs/available
memory 12,444,400 / 24,809,164 / 23,767,652 KiB, respectively (reserves
maintained). Persistent executable, logs and receipts:
`/home/yoon/dev/simple-completion-eddsa-owner-native-20261209/attempt3`;
earlier attempts at that directory root and `attempt2`.

The source was rebased from `6d1cb606891` onto `60415d146f9` at
`79064ba865cf5cee8634d5dc4ff359e31e03076d`. The 19 observed HIR module
paths and Git blob IDs are identical to the executed candidate, including
actual fixture and algorithm owner; the unrelated Vulkan provider changes
were not an input to the core-C fixture link. Preserve newer pack changes:
`simple_common` additive minor 1.16.0, ABI 1.16;
`simple_nogc_sync_mut` compatible patch 1.27.1, ABI unchanged 1.27.
A subsequent lint annotation documents the existing JWK signature
`Result<bool, text>` verdict; no functional source change is claimed.

Against those exact rebased base and candidate pins, the admitted Stage2
compiler/lib/MCP/LSP checks all exited 1 on both inputs; observable
normalized diagnostic multisets 27/157/1532/531 respectively, with zero
added or removed selected rows (only exact checkout and SCV snapshot
prefixes normalized). MCP interpreter integration exited 2 in both,
optional test command missing, zero assertions executed. These are
inherited failures, not broad verification PASS. Rebased Carbon version
check passed 16 packs, build plan passed (2 library rebuilds, 14 rebuild
and relink; no version bump required). Direct-env working/staged passed;
executable-spec layout count zero. Sync-I/O audit failed with 12
violations; the exact base output is identical. Retain the initial
primitive-audit finding of one moved public bare-primitive signature and
its scoped annotation correction. Gate logs:
`/home/yoon/dev/simple-completion-eddsa-owner-gates-20261209/rebased`.

This is real native qualification of the isolated EdDSA owner and its
raw/strict fixture with actual independent known-answer evidence, not
proof of generic RSA/ECDSA compatibility, installed SSOD ingress,
complete runtime closure or broad release readiness. The separate
SSOD access-session draft still requires strict typed claim/session
admission and its own bounded native qualification.

**Final manifest-only rebase.** Release advanced to `135cf72250c`
before landing. Candidate `c7a33a0f88c49b97da5ec81aac00cc0e54f1a9bd`
preserves the external pack updates and increments only the affected
floors: `simple_common` 1.17.0 / ABI 1.17; `simple_nogc_sync_mut`
1.29.1 / ABI 1.29 unchanged. All 19 observed closure module blob IDs
are identical to the previously reviewed `76af0e97e1e` candidate;
runtime and counterpart header unchanged. The previously qualified
native behavior and paired broad evidence are retained at their
actual source pins, with no repeated native or broad run. The exact
changed manifest passed the Carbon version check (16 packs, no
cycles) and build plan (2 rebuild, 14 rebuild-and-relink, 0 version
bumps required), using base `135cf72250c`. Logs are retained under
`/home/yoon/dev/simple-completion-eddsa-owner-gates-20261209/rebase2`;
the 19-blob comparison is retained under the native receipt directory
as `rebase2-closure-comparison.txt`.
