# `ssod serve` publishes and signs with keys that are in its source

- **Status:** CLOSED (2026-12-27, W5-SSOD-SECURITY-P1; `_deterministic_seed` removed and replaced by `SsodKeystoreV1` sealed OS CSPRNG keystore + `ServicePump` + native TLS + `ssod.admin` bearer auth; `serve` refused without `--insecure-loopback` or `--config` TLS).
- **Severity:** P1, security
- **Spec:** `test/03_system/app/ssod/ssod_serve_refused_spec.spl`

## What is wrong

`src/app/ssod/main.spl` made all four of its private keys with a formula in the
source: the key for tokens (OIDC), the two SSH certificate authorities (users and
hosts) and the key for the trust bundle. `ssod serve <host:port>` published
the public halves on any address that it was given, not only on loopback, and
printed no warning.

Everybody who reads the source has the private keys. So everybody can make
tokens, SSH user and host certificates and trust bundles that pass every check
against these keys. This needs no access to the server, and stopping the server
does not end it.

The program registers no client, so as shipped it answers no request with a
token. `POST /ssod/v1/sessions/revoke` needed no login.

## Which versions have it

| Version | In the source of the tag | In a published archive |
|---|---|---|
| rc.70 and earlier, rc.72, rc.73 | no | no |
| rc.71, rc.74 to rc.76 | yes | not looked at; `assemble-sdk-spk.shs` did not exist yet |
| rc.77 | yes | there is no GitHub release of it |
| rc.78 to rc.82 | yes | yes, in each `simple-bootstrap-*.spk`, as source: `src/app/ssod/main.spl` |

Seen in `simple-bootstrap-1.0.0-rc.78-linux-aarch64.spk` itself; for the other
archives it follows from `scripts/release/assemble-sdk-spk.shs`, which copies all of
`src/app`. Packages made from such an archive (`build-ubuntu-simple-deb.shs` reads
one) have it too when they keep `src/app`. No release script builds an `ssod`
binary, but `simple run src/app/ssod/main.spl serve <address>` starts it from an
unpacked archive. The keys are the same in all these versions.

## For somebody who ran it

1. Stop it.
2. Treat every token, SSH certificate and trust bundle that was checked against its
   keys as invalid, whoever seems to have made it.
3. Remove its keys wherever they are trusted: the two authorities in
   `TrustedUserCAKeys` and in `@cert-authority` lines of `known_hosts`, and the
   issuer `https://sso.local.lan` with its JWKS in every application. The keys are the
   same in every version. `ssod jwks` shows the one for tokens, `/ssod/v1/trust/bundle`
   of the old server showed the others.
4. Look at the logins that such an application or SSH server has accepted since.

## What was changed

`serve` ends with exit code 1 and says why; the code that listened is gone.
`jwks` says on stderr that these are demonstration keys that nobody may trust.

## Resolution (2026-12-27)

Closed at `5696959ed0eb24cbc6c20d27b63be436982512ef` on `release/1.0.0` (following
`980577fa55`..`83ac177d2c`): `_deterministic_seed` was removed entirely and
replaced with `SsodKeystoreV1` (4 OS CSPRNG Ed25519 seeds sealed with Argon2id +
ChaCha20-Poly1305), `ServicePump` + `PasswordPool`, native TLS, loopback-only
default bind, and `ssod.admin`-scoped bearer auth on privileged endpoints.
Verified 59/59 PASS across 12 specs (`doc/08_tracking/evidence/w5_ssod_security_p1_2026-12-27.md`).
