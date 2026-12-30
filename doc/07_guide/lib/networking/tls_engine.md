# TLS engine

`std.nogc_sync_mut.tls_engine.engine`: TLS 1.2 and 1.3 as bytes in, bytes out,
for a server or a client. No socket and no clock. The contract, with the order
of the calls and all limits, is the comment at the top of `engine.spl`.

What an owner must do:

- **Release on every way out.** The engine's memory is not the program's. In a
  pump session: `on_close`.
- **Keep the deadlines**: handshake 10 s, close 2 s. The engine has no clock.
- **Send `take_cipher_out()` also after a failure**: it holds the alert.
- **Take data as complete only after `CleanEnd`.** Any failure drops the
  decrypted bytes that were not read yet.
- **Do not write after the peer has closed.** Its close is answered at once; what
  it sent before can still be read. So a request that arrives together with the
  client's close_notify gets no answer, under TLS 1.3 as under 1.2.

## The private key file

It must be a regular, unencrypted PEM file, owned by the service's user or by
root, without any permission for group or others. Debian's habit, a key as
`root:ssl-cert` with mode 0640, is refused. Give the service its own copy:

    install -o ssod -g ssod -m 0600 /etc/ssl/private/site.key /etc/ssod/site.key

Renew the copy together with the certificate. The key's own name must not be a
symbolic link. Links in the directories before it are followed, so only root or
the service's user may be able to write to those directories.

## Checks

    sh scripts/check/check-runtime-tls-engine.shs

runs hostile input, floods and `openssl s_client` under ASan, UBSan and LSan.
