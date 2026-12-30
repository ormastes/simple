# ssod: operations and security properties

**`ssod serve` is NOT ready for production.** It stays marked not ready until an
independent review completes.

## Architecture (D2)

- Built on `std.nogc_async_mut.net_service.{ServicePump, PasswordPool, SvcConfig, program}`
  and the incremental smuggling-refusing `HttpRequestParser.feed_bytes`.
- `HttpServer` is intentionally **not** used: `ssod` state has a single owner with no
  lock, and `HttpServer` spawns threads per worker and leaks native memory per request.
- Decoupled per-slot HTTP boxes (`src/app/ssod/http_front.spl`): no `SvcSession` closure
  holds a reference to `SsodServiceV1` or `AuthorityStoreV1`. `ServicePump.new_with_keep`
  and `preallocate_slots` keep steady-state `_end_scope()` walk time O(1) in stored logins.
- One request per connection: every response sends `Connection: close` and
  `X-Content-Type-Options: nosniff`.
- One save per request before returning any answer; if `store_failed_v1()` is true,
  requests return `503 store_unavailable`.
- Password verification runs in jailed `PasswordPool` child processes via two-phase
  `ask_password_v1` / `told_password_v1`. Late answers for ended connections are
  discarded without creating sessions; `NoResult` and `Unavailable` count for nobody.
  Graceful drain waits for in-flight password checks before closing.

## Commands and Exit Codes

```text
ssod init        --state-dir DIR PASSPHRASE [--realm R] [--issuer URL]
ssod jwks        --state-dir DIR PASSPHRASE [--realm R] [--issuer URL]
ssod check       --config FILE
ssod serve       --config FILE [--stop-file FILE] [PASSPHRASE]
ssod serve       --state-dir DIR PASSPHRASE --accounts FILE --insecure-loopback
                 [--listen 127.0.0.1:8443] [--realm R] [--issuer URL]
                 [--max-memory-mb 512] [--max-sessions 4096] [--max-families 4096]
                 [--stop-file FILE]
ssod verifier    --name ACCOUNT PASSPHRASE
ssod status      --state-dir DIR
ssod reset-clock --state-dir DIR PASSPHRASE
```

- `0`: clean shutdown (SIGTERM, SIGINT, or stop file) / command succeeded
- `1`: runtime, store, audit, or reclaim failure (`SVC_EXIT_FAILED`)
- `2`: usage error (`SVC_EXIT_USAGE`)
- `3`: configuration or start-policy refusal (`SVC_EXIT_CONFIG`): root real or
  effective uid, pre-existing stop file, unpaired `tls.cert`/`tls.key`,
  `tls.required: true` without cert/key, non-loopback listen without
  `tls.required: true` or `tls.allow_cleartext: true`, state directory not mode
  `0700`, invalid `front.trusted`/`front.header`, unknown config key
- `75`: `max_memory_mb` reached after warmup; state saved and folded for supervisor restart

## Configuration (`SvcConfig` SDN)

```sdn
listen: ["127.0.0.1:8443"]
state_dir: "/var/lib/ssod"
passphrase_file: "/etc/ssod/passphrase"
realm: "local.lan"
issuer: "https://sso.local.lan"
max_memory_mb: 512
max_sessions: 4096
max_families: 4096
password_workers: 1
password_memory_mib: 128
password_waiting_per_worker: 4
password_deadline_ms: 5000
auth:
  accounts: "/etc/ssod/accounts.sdn"
audit:
  path: "/var/lib/ssod/audit.log"
tls:
  allow_cleartext: false
  required: false
  cert: ""
  key: ""
front:
  trusted: ["127.0.0.1", "::1"]
  header: "X-Forwarded-For"
```

## Trusted Front

Default: no front (`front.trusted` and `front.header` omitted). When configured:

- Only a listed socket address may send `front.header`. Any other socket sending it
  receives `400 untrusted_forwarded_header`.
- A listed front must send **exactly one** `front.header` containing **exactly one**
  literal IPv4 or IPv6 address (no comma lists, hostnames, ports, or zone identifiers).
- A forwarded address that is itself a listed front (including `::ffff:` IPv4-mapped
  equivalence) is refused with `400 forwarded_peer_is_trusted_front`.
- Login throttle, device authorization limits, and audit log entries use the resolved
  real peer address.

## Device Approval Route

- `POST /ssod/v1/device/approve`
- Requires `Content-Type: application/json`, a valid `ssod_session` login cookie
  (`401 login_required` otherwise), and a bounded JSON object with `user_code`
  (1..32 bytes).
- Wrong-code attempts are limited per `(principal, peer)` via a fixed-table
  `AuthThrottle(5, 300000, 900000)`, returning `429 too_many_attempts` with `Retry-After`.
- Successful approvals audit `device-approve` with the real peer and return
  `200 {"approved":true}`.

## State, Clock, and Limits

- State directory must have mode `0700` and be owned by the running non-root user.
- `ssod serve` refuses real or effective uid `0`.
- Native TLS termination uses `std.nogc_async_mut.net_service.tls` (`TlsEngine`,
  OpenSSL TLS 1.2/1.3 memory-BIO, ALPN `["http/1.1"]`, 10 s handshake deadline).
  Configure `tls.cert` and `tls.key` together (unencrypted PEM, private key
  mode `0600`, no trailing symlink). Set `tls.required: true` to permit
  non-loopback binds without `tls.allow_cleartext: true`; every connection on a
  TLS-configured listener starts in the TLS handshake state immediately, so
  plain HTTP is rejected before `HttpRequestParser` runs.
- Plain HTTP listens on loopback only unless `tls.allow_cleartext: true` (the
  CLI `--state-dir` shorthand requires `--insecure-loopback`).
- `authority.db`, `authority.db.wal`, `authority.db.clock`, and `keystore.sdn` must be
  backed up together while stopped. Rollback of the whole state directory is not detected.
- Clock rollback beyond 120 seconds is refused with `503 clock_wrong`; use
  `ssod reset-clock` after fixing a forward-jumped clock.
- Memory policy: `max_memory_mb` enforces the step gap (a step of less than a day
  between restarts is avoided in the early-startup window by switching to `no new sessions`).

## Measurements (2026-12-26, native `--release`)

Measured with `test/03_system/ssod/ssod_keep_walk_native.spl`:

| Mode | `logins=0` median `_end_scope` CPU | `logins=4096` median `_end_scope` CPU | `full_keep=true` control (4,096) | Freed objs (0 / 4,096) | `healthy` / `grew` |
|------|-------------------------------------|----------------------------------------|----------------------------------|------------------------|--------------------|
| Plain | 75 us (0.075 ms) | 297 us (0.297 ms) | 3,424 us (3.424 ms) | 133 / 133 | `true` / `false` |
| `MALLOC_PERTURB_=165` (`tcache_count=0`) | 80 us (0.080 ms) | 317 us (0.317 ms) | 3,460 us (3.460 ms) | 133 / 133 | `true` / `false` |

End-to-end exit suite `test/03_system/ssod/ssod_exit.shs ./build/ssod-d2/ssod` (under `MALLOC_PERTURB_=165 GLIBC_TUNABLES=glibc.malloc.tcache_count=0`): 23/23 PASS.

## Verification

- `test/03_system/ssod/ssod_http_front_native.spl`
- `test/03_system/ssod/ssod_password_pool_native.spl`
- `test/03_system/ssod/ssod_device_approve_native.spl`
- `test/03_system/ssod/ssod_keep_walk_native.spl`
- `test/03_system/ssod/ssod_exit.shs <native ssod>`
- `test/01_unit/app/ssod/ssod_{http_front,password_pool,config,trusted_front,device_approve}_spec.spl`
