# TLS facade cannot upgrade an existing fd — STARTTLS (SMTP 587 / IMAP 143) is unimplementable
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Date: 2026-08-25
- Area: runtime / src/lib/nogc_sync_mut/io/tls_sffi.spl / app llm_caret mail
- Status: OPEN (runtime lane)

## Symptom
`mail_send` with `[mail] smtp_port: 587` (and any IMAP-with-STARTTLS setup on
143) must refuse: after the plaintext `STARTTLS` handshake succeeds, the live
TCP socket has to be wrapped in a TLS client session IN PLACE, and no runtime
entry point can do that. The client-side negotiation itself is fully
implemented and spec-proven (src/app/llm_caret/infra_mail_starttls.spl,
test/01_unit/app/llm_caret/infra_mail_starttls_spec.spl); only the socket
upgrade is missing.

## Evidence that no backing extern exists
- `src/runtime/runtime.h` rt_tls_* surface (lines 388–396): connect-by-host /
  connect-by-address only; every entry creates its OWN socket.
- `src/runtime/runtime_https_openssl_core.c:363`: `SSL_set_fd(connection->ssl,
  connection->fd)` is already used internally by `rt_tls_client_connect` —
  the OpenSSL mechanism exists, it is just not reachable for a caller-owned fd.
- `src/compiler_rust/runtime/src/value/net_tls.rs`: no from-fd/upgrade entry.
- Declaring the extern anyway is forbidden: an unbacked extern silently
  returns nil (.claude/rules/vcs.md, unbacked-extern ratchet).

## Needed runtime symbol (C-side design, ~10 lines)
```c
/* Wrap an ALREADY-CONNECTED socket in a TLS client session.
 * Takes ownership of fd on success (rt_tls_client_close closes it);
 * on failure the fd is left open and owned by the caller.
 * server_name: SNI/verification hostname (rt string handle).
 * Returns a TLS handle (>0) or <=0 on handshake failure. */
int64_t rt_tls_client_from_fd(int64_t fd, int64_t server_name) {
    SimpleTlsConnection *c = simple_tls_connection_alloc();
    if (!c) return 0;
    c->fd = (int)fd;                      /* skip the connect() path */
    if (!simple_tls_handshake(c, rt_text_cstr(server_name)))  /* SSL_new +
        SSL_set_fd(c->ssl, c->fd) + SSL_connect, as rt_tls_client_connect
        already does from line 363 */
        { simple_tls_connection_free_no_close(c); return 0; }
    return simple_tls_register(c);
}
```
Rust seed: mirror in net_tls.rs (rustls `ClientConnection` over a
`TcpStream::from_raw_fd`) + interpreter_extern registration, or an honest
error until implemented — never a silent nil.

## Facade to add once backed
`tls_upgrade_fd(fd: i64, host: text) -> TlsClientConnection` in
tls_sffi.spl; then wire `app.llm_caret.infra_mail_starttls.starttls_begin/feed`
into infra_mail after `STARTTLS`→`220` (SMTP) / tagged `OK` (IMAP), and add a
third live row to scripts/check/check-llm-caret-infra-live.shs.

## Refusal today
infra_mail refuses before connecting:
"mail_send: smtp_port 587 needs STARTTLS: mail: port 587 needs STARTTLS, and
the runtime has no in-place TLS upgrade (missing rt_tls_client_from_fd; ...)".



---

## Lane disposition 2026-11-13 (p3-misc-b)

runtime feature gap (fd upgrade); owner: TLS facade lane.
## 2026-11-30 lane p3-y2: runtime upgrade implemented; infra_mail wiring remains

The missing runtime entry point now exists in every lane. It is named
`rt_tls_client_upgrade_tcp(tcp_fd, server_name) -> i64`, mirroring the
server-side `rt_tls_server_upgrade_tcp` that already shipped. On success it
consumes the TCP handle. On failure it returns -1 and leaves the socket open
and owned by the caller.

- Rust runtime (`value/net_tls.rs`): `rt_tls_client_upgrade_tcp`, plus
  `tls_client_upgrade_stream` for the interpreter. The handshake runs eagerly,
  like `rt_tls_client_connect`, under the same platform verifier. The
  registration and handshake code is shared with the connect path
  (`register_tls_client_and_handshake`).
- Interpreter (`interpreter_native_net.rs`): `rt_tls_client_upgrade_tcp_interp`
  over the interpreter's socket table. It is registered in
  `interpreter_extern/mod.rs`, and the symbol is listed in `runtime_symbols.rs`,
  `lib.rs` and `value/mod.rs`.
- C runtime (`runtime_https_openssl_core.c`, `runtime.h`): `simple_tls_connect_impl`
  takes an `existing_fd`. The upgrade sets `O_NONBLOCK`, which the
  deadline-polled TLS I/O expects. On failure it restores the caller's flags and
  does not close the fd. There is also a `-1` stub for builds without OpenSSL or
  on Windows. Because of this twin, the symbol is not single-lane.
- Facade (`src/lib/nogc_sync_mut/io/tls_sffi.spl`): the
  `tls_upgrade_tcp(tcp_fd, server_name) -> Result<TlsClientConnection, text>`
  facade and the backed extern, both exported.

Verification:

- `cargo test -p simple-runtime --features runtime-tls --lib server_upgrade_tests`
  passes 6/6. `client_starttls_upgrade_wraps_the_registered_plain_stream` runs a
  real SMTP-style exchange (`220` / `STARTTLS` / `220`), upgrades the client in
  place against the fixture CA, does a ping/pong echo, and checks that the TCP
  handle is consumed. `failed_client_upgrade_returns_minus_one_and_keeps_the_plain_stream`
  covers the failure path.
- The fresh seed (`C:/dev/lanes/p3-y2-simple.exe`) passes 3/3 on
  `test/01_unit/lib/nogc_sync_mut/io/tls_upgrade_tcp_spec.spl`: an invalid handle
  is refused, a listener is refused and stays registered, and a handshake against
  a non-TLS peer that hangs up returns Err while the plain socket can still be
  closed.

**Status: open (partially fixed).** The recorded symptom still reproduces at this commit (`mail_send` refuses 587), so the remaining work is implementation, not verification:

1. `app.llm_caret.infra_mail` still refuses `smtp_port: 587` before connecting.
   `starttls_begin`/`starttls_feed` are not yet driven over a live socket and
   handed to `tls_upgrade_tcp`. `infra_mail_starttls.spl` and its spec still name
   the old `rt_tls_client_from_fd` gap text (`STARTTLS_MISSING_RUNTIME_SYMBOL`,
   spec `:139`/`:141`). These must change together with the wiring.
2. A live-row check needs a STARTTLS server whose certificate the platform
   verifier trusts (`check-llm-caret-infra-live.shs`). None is available here.
3. The C twin was checked by review only, because this Windows host has no POSIX
   or OpenSSL headers.

---

## 2026-12-08 — ARM64 Linux P3 audit (a3-5)

- Fixed `test/01_unit/lib/nogc_sync_mut/io/tls_upgrade_tcp_spec.spl` (`var addr = ""` declared before `unsafe(capabilities: [ffi])` block so `addr` stays in scope); verified `3/3 PASS` (`outcome=OK`) via `bin/local/simple test --mode=interpreter`.
- Verified `test/01_unit/app/llm_caret/infra_mail_starttls_spec.spl`: `8/8 PASS` (`outcome=OK`), and `test/01_unit/app/llm_caret/infra_mail_timeout_spec.spl`: `3/3 PASS` (`outcome=OK`).
- Status stays `open`: `infra_mail` 587/143 STARTTLS wiring and live trusted-certificate STARTTLS verification remain unimplemented/unrun.

## Resolved 2026-12-08 (app lane)
The runtime half landed as `rt_tls_client_upgrade_tcp` behind
`std.nogc_sync_mut.io.tls_sffi.tls_upgrade_tcp` (and re-exported on `app.io.tls_sffi` / `app.io.tls_ffi`). `mail_send` on 587 now runs
EHLO -> STARTTLS -> 220 -> in-place upgrade -> EHLO -> AUTH via
`SmtpSubmitState` (`src/app/llm_caret/infra_mail_starttls.spl` + `infra_mail.spl`) and never sends
AUTH before the upgrade. `mail_list` / `mail_read` on IMAP 143 now also run
CAPABILITY -> STARTTLS -> OK -> in-place upgrade -> CAPABILITY -> LOGIN via
`ImapLoginState` (`_imap_starttls_login` in `src/app/llm_caret/infra_mail.spl`)
and never send LOGIN before the upgrade.

Verification (2026-12-08, ARM64 Linux):
- `cc -fsyntax-only -Isrc/runtime src/runtime/runtime_https_openssl_core.c`: 0 errors.
- `test/01_unit/lib/nogc_sync_mut/io/tls_upgrade_tcp_spec.spl` (`--mode=interpreter`): `3 total, 3 passed, 0 failed`.
- `test/01_unit/app/llm_caret/infra_mail_submission_starttls_spec.spl` (`--mode=interpreter`): `4 total, 4 passed, 0 failed`.
- `test/01_unit/app/llm_caret/infra_mail_imap_starttls_spec.spl` (`--mode=interpreter`): `8 total, 8 passed, 0 failed`.
- `test/01_unit/app/llm_caret/infra_mail_starttls_spec.spl` (`--mode=interpreter`): `8 total, 8 passed, 0 failed`.
- `test/01_unit/app/llm_caret/infra_mail_timeout_spec.spl` (`--mode=interpreter`): `3 total, 3 passed, 0 failed`.
- Status: `fixed`.
