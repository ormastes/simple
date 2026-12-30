# A redirect to another host passed the loopback check (2026-12-25)

`validate_loopback_redirect_uri` (`src/lib/nogc_sync_mut/security/sso/pkce_v1.spl`)
compared the beginning of the address. `http://127.0.0.1:1@other.example/` begins
like an address of this machine, but "127.0.0.1:1" is a user name there and the host
is `other.example`. Only an administrator registers a redirect, and a request must
name exactly the registered one, so nobody else could use it.

Repaired in the same commit: host and port are parsed. Allowed are https with a host
and without "@", and http to 127.0.0.1 or [::1] with a port from 1 to 65535. An
address with a backslash is refused.

Case: `test/01_unit/lib/security/ssod_hardening/ssod_one_caller_spec.spl`, "a redirect
of a client": red with the old comparison, green with the repair.
