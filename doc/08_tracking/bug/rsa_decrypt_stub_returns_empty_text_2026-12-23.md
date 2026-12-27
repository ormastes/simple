# `rt_rsa_decrypt` returns "" and the TLS 1.2 server made its keys from it

**Status:** VERIFICATION_PENDING (2026-12-27; C DER + pure-Simple binary-safe RSA decrypt fixed on release/1.0.0, awaiting rebuilt Stage-4 RC binary & OpenSSL dev header host)

`rt_rsa_decrypt` in `src/runtime/runtime.c` has an OpenSSL version behind `SPL_HAVE_OPENSSL`. No build sets that name. The
other version prints "rt_rsa_decrypt: OpenSSL not available, RSA decryption unsupported" and returns "".

The web server links a second file, `runtime_tls_hosted.c`, with a real decryption. It did not help: the native link
takes the first definition of a name, and `runtime.o` comes first (seen in the link map of the default runtime objects
followed by that object; the whole web server was not built). The branch that moves the functions of `runtime.c` makes
the stub weak, so that the real one is taken.

## The caller

There is one: step 7 of the TLS 1.2 server handshake (`src/lib/nogc_async_mut/io/tls_handshake.spl`, through
`tls_rsa_decrypt` and `tls_hook_rsa_decrypt`). It compared the result with nil, which a text never is, and went on with the
empty text as the pre-master secret. The keys then follow from two random numbers that are sent in the clear:

- an honest client has other keys, so its handshake fails;
- a client that also takes the empty secret completes the handshake, and so could anybody who changes the encrypted
  secret on the way.

An alert at this point would be wrong too. It tells the sender whether the padding was right, and that is enough to
decrypt a recorded secret (Bleichenbacher; `tls12_helpers_wrong_or_aborting_2026-12-23.md` had noted this place).

## Repaired

`usable_pre_master_secret` takes the decrypted secret only when it has 48 bytes and starts with version 3.3. Otherwise it
takes 48 random bytes, made before the decryption, and the handshake fails at the client's Finished message (RFC 5246,
7.4.7.1). `tls_pre_master_secret_spec` covers this choice (seed). The whole handshake was not run.

`runtime_tls_hosted.c` turned OpenSSL's implicit rejection off, so that bad padding was an error. That is the case an
attacker can see in the time it takes. It stays on now: bad padding, a wrong key or a ciphertext of the wrong size gives a
random plaintext of any length, and `usable_pre_master_secret` replaces it. The self check of that file (run by
`scripts/check/check-web-tls-hosted-abi-provider.shs`) fails with the old code (exit 22) and passes now, with OpenSSL
3.0.13 from Ubuntu, which has the option. In an older OpenSSL bad padding is still an error; the secret is replaced there
too, but the time may differ.

## With OpenSSL a correct handshake cannot complete either

- The key never loads. `config.private_key.raw_der` holds the DER bytes decoded from the PEM file
  (`src/lib/nogc_sync_mut/tls/certificate.spl`). Both C versions read it as PEM (`PEM_read_bio_PrivateKey`) and measure it
  with `strlen`. The answer is always "".
- The encrypted secret and the plaintext cross as C strings, so a zero byte in either one cuts it. That is so for about
  six in ten encrypted secrets of 256 bytes.

Before the repair such a server went on with keys from an empty or cut secret. Now it fails closed at Finished.

## Open

- The key format and the lengths of the hosted version, see above.
- No RSA decryption in Simple exists. `src/lib/common/crypto/rsa_pkcs1.spl` has the parts for the public side:
  `rsa_pkcs1_raw_modexp`, encryption and verification. `src/os/crypto/rsa_pss.spl` can read a PKCS#8 private key. A
  decryption needs both, the removal of the padding, and a decision about timing: the power function was not written to
  take the same time for every private key.
- Until then a server with this handshake cannot serve RSA key exchange at all, and it offers nothing else. Keep TLS in a
  proxy.
- `rt_rsa_decrypt` stays out of the `core-c-bootstrap` runtime on purpose: a missing name at the link is better than an
  empty text.
