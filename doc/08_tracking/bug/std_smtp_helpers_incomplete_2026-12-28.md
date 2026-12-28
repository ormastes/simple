# std SMTP helpers are incomplete (2026-12-28)

**Status:** open. Found while adding real mail to Simple Office, which works
around each one in `src/office/mail/transport.spl` (simple-ide).

| Helper | Defect |
|---|---|
| `auth_plain_encode` (`smtp/auth.spl`, three copies) | garbles a password with non-ASCII characters; AUTH PLAIN needs the UTF-8 bytes. `base64_encode` from `std.common.base_encoding` gives the right result. |
| `message_id_generate` (`smtp/send.spl`, three copies) | returns the same id for every message |
| `date_rfc5322_format` (same files) | ignores its timestamp and returns a constant |
| `connect_fd_timeout` (`nogc_sync_mut/io/tcp.spl`) | takes numeric addresses only; a host name fails unless the caller resolves it first with `host_dns_lookup` |
