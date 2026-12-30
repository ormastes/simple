# SimpleOS advanced services: replan (2026-12-22)

Scope: SSH server/client + SFTP, FTP/FTPS server and client, SSO/security
servers (`ssod`, `ssecd`), one nogc-async service base, file explorer with
remote backends, terminal client. Target: production level, proven by tests in
section 6.

Bases read: `ormastes/simple` `release/1.0.0` `14a0779ff03` (worktree
`<simple-adv-lib>`), `ormastes/simple-os` `main` `26466c0`
(`<simple-os-adv>`). Paths below are relative to the repo named in
each row; `lib:` = simple, `os:` = simple-os.

This file lives in `doc/03_plan/os/services/` because
`doc/03_plan/os/simpleos/` holds 16 files against a fan-out baseline of 11
(`scripts/check/directory_fanout_baseline.txt:24`); a 17th file would grow a
grandfathered violation.

Supersedes, for these components only: the file-manager row of
`simpleos_p0_p1_hardware_foundation_desktop_server.md:210`, section 15 status of
`infra/security/security_sso_architecture_implementation_plan.md`, and the
never-created contract names in `agent_tasks/simpleos_secure_web_db_servers.md`.

## 1. Status board

Update this table on every lane state change.

| Lane | Wave | Repo | Class | State | Owner | PR | Last evidence |
|---|---|---|---|---|---|---|---|
| L1 BASE | 1 | lib | hard (runtime-near) | running | Opus lane | - | - |
| L2 SSOD-SEC | 1 | lib | hard (security/crypto) | running | Opus lane | - | - |
| L3 SSHD-SEC | 1 | os | hard (security) | running | Opus lane | - | - |
| L4 FTP-CORE | 2 | lib | routine | waits L1 step 0 | - | - | - |
| L5 FTPD | 2 | lib | hard (security) | waits L1, L2a, L4 | - | - | - |
| L6 SSOD-HTTP | 2 | lib | hard (security) | waits L1, L2 | - | - | - |
| L7 OS-NET | 3 | os | hard (kernel-near) | waits L1 | - | - | - |
| L8 SFTP-CLIENT | 3 | os | routine+ (protocol) | waits L4 (trait) | - | - | - |
| L9 TLS-FTPS | 3 | lib | hard (crypto) | waits L5 | - | - | - |
| L10 EXPLORER | 4 | os | routine | waits L4, L8 | - | - | - |
| L11 TERMINAL | 4 | os | routine | waits L8 step 0 | - | - | - |
| L12 SSHD-PUMP | 4 | os | hard (compiler-near) | waits L7 | - | - | - |
| L13 SSECD-IPC | 5 | lib | hard (security) | waits L1 | - | - | - |
| L14 SSO-LOGIN | 5 | lib+os | hard (security) | waits L3, L5, L6 | - | - | - |

## 2. What exists, with real maturity

"Real" means: runs against a peer it did not write. Nothing below has that
evidence today except the QEMU OpenSSH login specs.

| Piece | Where | Size | Real maturity | Evidence |
|---|---|---|---|---|
| sshd | os: `apps/sshd/` | 43 files, 13.1k lines | Protocol engine is broad (curve25519, ed25519/rsa/ecdsa host keys, AES-GCM/CTR, ETM MACs, rekey, pty, SFTP v3). Server shell is not production: one connection at a time, plaintext passwords, SFTP not published. A credential seam exists (`SshdCredentialProvider`, `sshd.spl:490-497`, refuses start with no authorized key); the product module still exports a default-account builder that the x86_64 SSH test entries and 4 specs use. | sequential loop `sshd.spl:717-728`, blocking `session.run()` `:772`, `:821`; `db.add_user("root", "simpleos")` and `("user", "password")` `ssh_auth.spl:227-228`; "plaintext storage" `ssh_auth.spl:140`; SFTP "stays unpublished until ... per-principal atomic VFS capability" `sshd.spl:707-709`; 6-attempt budget `ssh_auth.spl:30` |
| SFTP path check | os: `apps/sshd/ssh_sftp_namespace_v3.spl:61-87` | - | Rejects NUL, `.` and `..` components, over-long paths. No per-principal root, no symlink-escape check. | same file |
| sshd network path | os: `kernel/net/rt_net_socket_facade.spl` | - | sshd calls `rt_net_*` directly; the facade carries SSH-specific helpers (`rt_net_send_ssh_banner` `:510`). Not the std TCP seam. | `sshd.spl:17-19` |
| ssh client | os: `apps/ssh_client/` | 9 files, 1.9k | Transport, kex, auth, channel, known_hosts over `nogc_sync_mut.io.tcp`. Reuses sshd codecs. No SFTP client anywhere (`SSH_FXP_`/`sftp` appear only under `apps/sshd`). | import census of `apps/ssh_client/*.spl` |
| FTP protocol | lib: `nogc_sync_mut/ftp_utils.spl` (525), `nogc_async_mut/ftp_utils.spl` (527) | 2 near-identical copies (10 diff lines) | Pure helpers only: reply codes, command strings, parsers. Tested by `test/01_unit/lib/nogc_async_mut/ftp_utils_spec.spl`. | file outline |
| FTP client facade | lib: `nogc_sync_mut/io/ftp_sffi.spl` (399), `src/app/io/ftp_sffi.spl` (350), 5 tiny re-export files in `gc_sync_mut/io`, `gc_async_mut/io`, `nogc_async_mut/io`, `app/io` | - | Dead: sits on `rt_ftp_*` externs defined nowhere in `src/runtime` or the seed; 25 `rt_ftp_` rows in `scripts/check/unbacked_extern_baseline.txt`. | grep, baseline count |
| FTP server | - | 0 | Does not exist. | - |
| ssod server | lib: `src/app/ssod/main.spl` (99) | - | Demo loop. Signing seeds are constants; blocking accept; one 64 KB read; reason phrase always `OK`; no TLS; no limits. | `main.spl:11-26`, `:74-90` |
| ssod library | lib: `nogc_sync_mut/security/ssod/` (6 files, 1.5k), `security/sso/` (4 files) | - | Logic exists (PKCE, device flow, refresh rotation, DPoP, SSH CA, JWT). Not safe to expose: `/oauth2/authorize` takes `principal_id` from the request body with no login (`ssod_server_v1.spl:411`); auth code = `sha256("authcode|seq|client|principal|now")` (`:243`); refresh tokens = `sha256` of the code and time (`:315`, `:329`, `:356`); ids are `"{prefix}-{seq}"` (`authority_store_v1.spl:125-126`); `/ssod/v1/sessions/revoke` has no caller check. Store and vault do no file I/O (0 matches for file/fsync calls in `authority_store_v1.spl`, `vault_store_v1.spl`). | lines cited |
| ssecd | lib: `src/app/ssecd/main.spl` (41) | - | Prints `status`/`providers`. No IPC listener. Registers Linux/Windows/macOS capability records only; the SimpleOS and BSD providers exist in `security/providers/` but are not registered. | `main.spl:22-27` |
| SSO plan phases 0-5 | lib: `security_sso_qualification_report_v1.md` | - | All claimed merged. Evidence is in-process specs on one Windows interpreter. Of 45 spec files under `test/01_unit/lib/security` and `test/03_system/security`, none opens a socket and only the crypto reference harness runs a process. | report section 2; grep |
| Async TCP | lib: `nogc_async_mut/io/tcp.spl` | 126 | Not async: every method is a blocking sync call wrapped in `Future.from_value`. | `tcp.spl:18-32`, `:66-72` |
| IoDriver | lib: `nogc_async_mut/io/driver.spl` | 1062 | The real base: submit/poll completions, byte-safe recv/send (`submit_send_bytes` `:570`), timers, lazy `rt_event_loop_create` (`:344-347`) with a no-event-loop branch (`:700-712`). Used by `http_server` workers. Never proven in a native rc.78 binary. | lines cited |
| http_server | lib: `nogc_async_mut/http_server/` | 14k | Worker threads, each with EventLoop + IoDriver; supervisor; TLS 1.2 server handshake + TLS 1.3 record adapter; rate limit, CSRF, security headers, access log. Native threads + event loop unmeasured on rc.78. | `server.spl:1-32`, `worker_owner.spl:1-30,63-65` |
| Server lifecycle contract | lib: `common/contracts/execution/simpleos_server_v1.spl` (399) | - | `ServerLifecycleV1`: states, quota (workers, connections, tasks, queue bytes, startup/drain timeouts), receipts. Already used by os `services/web/web_service.spl:31-68` and `apps/dbd`. | file outline |
| Supervisor, audit | lib: `common/process/supervisor_v1.spl` (772); `nogc_sync_mut/security/audit_chain.spl` (482) | - | Restart policy; hash-chained append log with file I/O and verify. | outlines |
| `service/`, `daemon_sdk/` | lib: `nogc_async_mut/service/*` (9-17 lines each), `daemon_sdk/daemon.spl` (9) | - | Stubs. Not a base. | `wc -l` |
| `net/pure_server.spl` | lib: `nogc_async_mut/net/` (277) | - | A routing policy table (capabilities, preflight), not a server. | outline |
| SimpleOS TCP seam | os: `kernel/net/tcp_shim.spl` | - | Implements `rt_io_tcp_*` (bind, accept, accept_timeout, connect, read, write, close, timeouts, shutdown) over the netstack. Missing: every `rt_event_loop_*` and `rt_io_tcp_write_bytes`, both declared by `driver.spl:70,104-110`. A per-handle completion-queue shim exists but is marked "B3 stub" (`kernel/net/driver_shim_state.spl:1-4`). `services/web/web_service.spl` wraps `HttpServer`, but its spec only calls in-process `dispatch()`; `start()` on SimpleOS has no evidence. | function list; repo-wide grep finds no definition (grep, not a link test) |
| File explorer | os: `apps/file_explorer/` | 4 files, 996 | Model/view/app split, sort, search, preview. Launcher opens directories with it (`services/launcher/launcher.spl:520`); listed in `packages/os_packages.spl:308`. | - |
| File manager | os: `apps/file_manager/file_manager.spl` | 291 | Listing + launch only. Holds the registry identity `/sys/apps/file_manager` (`kernel/loader/app_registry.spl:180`, `disk_launch_manifest.spl:26`, `desktop_qemu_contract.spl:221`). | - |
| Terminal emulator | os: `apps/terminal/terminal.spl` | 528 | Cell grid, bounded scrollback, ANSI state machine, local command execution. No remote transport. | header |
| `src/app/terminal` | lib | 479 | A device-terminal CLI (TRACE32/serial/telnet/ssh planners), not an emulator. Its `ssh_terminal` sits on 16 unbacked `rt_ssh_*` externs. | `main.spl:1-10`; baseline count |
| Remote FS interface | - | 0 | None. `std.fs_driver` has `FsDriver`, `FsError`, `FileStat`, `DirEntry`, a mount table. | `fs_driver/ops.spl:11-16` |

## 3. Decisions

### D1. One service base = IoDriver at the bottom, two drivers on top, one policy layer

- **Seam:** the `rt_io_tcp_*` / `rt_event_loop_*` extern set. Hosted: C runtime.
  SimpleOS: `kernel/net/tcp_shim.spl`. No service calls `rt_*` or `rt_net_*`
  itself.
- **L1 engine:** `IoDriver` (`nogc_async_mut/io/driver.spl`). It is the only
  module that is already completion-based, byte-safe and timer-aware.
- **L2 stream driver (new):** `ServicePump` in `nogc_async_mut/net_service/`.
  Protocols are sans-I/O `ServiceSession` state machines; the pump owns
  listeners, connections, deadlines and limits. Single thread per pump, no
  locks. sshd, ftpd and ssecd attach here.
- **L2 HTTP driver (existing):** `HttpServer`. **ssod is served by it**: ssod
  becomes handlers registered with the existing router; the ad-hoc parser in
  `src/app/ssod/main.spl` is deleted. Reason: a second HTTP parser, TLS path
  and rate limiter would be the duplication the goal forbids, and
  `web_service` on SimpleOS already wraps `std.http_server`.
- **Policy layer (new, shared by both drivers):** `ServerLifecycleV1` for
  state/quota/receipts, plus `net_service/policy` for limits, auth throttle,
  audit and config (D5).
- **Not part of the base:** `io/tcp.spl` Async* (kept, documented as blocking;
  no new users), `service/`, `daemon_sdk/`, `pure_server.spl`.
- **Missing today:** the pump; per-connection deadlines; per-peer caps; auth
  throttle; SimpleOS `rt_event_loop_*` and `rt_io_tcp_write_bytes`; any native
  proof of IoDriver.
- **SimpleOS attach:** L7 adds the missing symbols to `tcp_shim.spl`. First
  step returns -1 from `rt_event_loop_create` so IoDriver takes its
  no-event-loop branch; if that branch cannot serve two idle clients fairly,
  L7 implements readiness over the netstack. No second backend trait in lib.
- **Not unified now:** HttpServer workers are not rebuilt on ServicePump. Both
  share IoDriver and the policy layer; merging them is not needed for any exit
  test here.

### D2. FTP

- **Layout (lib):** `common/ftp/` owns pure protocol (replies, command parse,
  path normalisation, LIST/MLSD formats, PORT/EPRT/PASV/EPSV codecs).
  `nogc_async_mut/ftp/` owns the client engine, the server session, the data
  channel and the `RemoteFs` adapter. `src/app/ftpd/` and `src/app/ftp/` are
  thin CLIs. SimpleOS packaging is a wrapper under os `apps/ftpd/` (L7).
- **`ftp_utils.spl` (2 copies):** content moves to `common/ftp/`; both files
  become `export use` facades so existing imports and the two specs keep
  working. No third copy.
- **`ftp_sffi` and `rt_ftp_*`:** delete every `rt_ftp_*` extern. Keep the
  public names in `nogc_sync_mut/io/ftp_sffi.spl` (`ftp_connect`, `ftp_list`,
  `ftp_download`, `ftp_upload`, ...) and re-back them on the pure client.
  `src/app/io/ftp_sffi.spl` becomes a re-export of the lib one. The same PR
  removes the 25 `rt_ftp_` rows from `unbacked_extern_baseline.txt` (a stale
  row fails the ratchet). The frozen `llm_caret/infra_storage.spl` does not
  import the facade (it only names it in an error string), so it is untouched.
  Seed-side `src/compiler_rust/lib/std/src/host/common/net/ftp.spl` is seed
  code and out of scope.
- **RFC scope:** 959 minimum set plus `APPE REST ABOR STAT SYST NOOP RNFR RNTO`;
  2428 `EPSV EPRT`; 2389 `FEAT OPTS`; 2640 `UTF8`; 3659 `MLSD MLST SIZE MDTM
  REST STREAM`; 4217 `AUTH TLS PBSZ PROT`; 2577 rules as tests. Stream mode,
  file structure only. TYPE A for listings; file transfer in TYPE A is refused
  with 504. No anonymous login unless configured. No `SITE`, no ACCT, no
  block/compressed mode, no FXP.
- **Server defaults:** passive only; `PORT`/`EPRT` off unless enabled, and then
  only to the control peer's address and a port >= 1024; a passive data
  connection is accepted only from the control peer's address; passive ports
  from a configured range, single use, 30 s to connect.
- **TLS:** explicit FTPS only (no implicit port 990), on std TLS, lane L9.
  Until L9 lands ftpd binds loopback only unless config sets
  `allow_cleartext: true`; with TLS configured, `USER` before `AUTH TLS` gets
  534 and `PROT C` data is refused.
- **Client oracle:** `python3 -m twisted ftp -p <port> -r <anonymous dir>
  --auth memory:<user>:<password>` (Twisted 24.3.0 is installed; no Python
  source is committed). `--password-file` never matches under Python 3, a
  logged-in user is served from `/home/<user>` whatever `-r` says, and it
  listens on every interface: run it only in private mount and network
  namespaces, as `test/03_system/ftp_client/ftp_client_steps.shs` does. It
  implements PASV and PORT only. Server oracles: `tnftp`
  (`/usr/bin/ftp`), `busybox ftpget/ftpput`, `openssl s_client -starttls ftp`.

### D3. ssod

- **Claimed versus done:** phases 0-5 delivered library logic with in-process
  specs. Not done: a server, key custody, user authentication, unpredictable
  secrets, endpoint authorisation, persistence, TLS, any run against a peer.
  Treat the phase table as "library merged", not "qualified".
- **Key custody:** four independent Ed25519 keys (OIDC signing, SSH user CA,
  SSH host CA, trust bundle), generated from the OS CSPRNG by `ssod init`,
  sealed in a `VaultEnvelopeV1` (ChaCha20-Poly1305, key from Argon2id over an
  operator passphrase read from a file descriptor or `--passphrase-file`) in a
  0600 keystore file. `ssod serve` fails closed without a keystore.
  `SsodKeystoreV1` is file persistence over the existing `VaultStoreV1`
  (which already has password lock/unlock and sealed records but no file
  I/O), not a second vault.
  `_deterministic_seed` leaves `src/app/ssod/main.spl`; fixed seeds live only
  in spec fixtures. `kid` = key thumbprint; JWKS publishes current + previous.
  ssecd-held keys replace the passphrase in L13, not before.
- **Secrets:** auth codes, refresh tokens, device codes, session ids and login
  cookies are 32 CSPRNG bytes, stored as SHA-256 digests.
- **Authentication:** `/oauth2/authorize` requires an ssod login session;
  the `principal_id` body field is removed. Login = password against the
  shared account store (D5) or WebAuthn. Admin endpoints (revoke, enrolment
  approval, client registration) require an access token with scope
  `ssod.admin`.
- **HTTP front:** `ServicePump` + incremental `HttpRequestParser` (D2 ruling,
  2026-12-25: `HttpServer` is out because it uses threads per worker while ssod
  state is single-owner without locks, and its native memory grows per request).
  One request per connection, `Connection: close`, `X-Content-Type-Options: nosniff`.
  Optional trusted reverse front configured via `front.trusted` and `front.header`.
- **TLS:** HTTPS required for any non-loopback bind, using http_server's TLS
  with cert/key from config. Loopback HTTP needs `--insecure-loopback`. Until
  L9 proves native TLS interop, ssod is loopback only.
- **Persistence:** `AuthorityStoreV1` stays the single writer and gains a
  durable backend on the embedded engine (`PureDatabase.open(path)`,
  `database/pure_sql/_PureDatabase/pure_database.spl:458`). Each mutating
  operation is one transaction; refresh rotation and code redemption are
  consume-once across restart. No external SQLite.

### D4. One owner each

- **File explorer/manager:** owner is os `apps/file_explorer/`. `file_manager`
  goes: its launcher/registry identities (`/sys/apps/file_manager`,
  `/usr/bin/file-manager`, FAT32 leaf) are re-pointed at the explorer, its
  spec cases move, then `apps/file_manager/` is deleted (L10). The painted
  mock `render_file_manager` in `compositor/app_content.spl` is compositor
  code and stays outside this effort.
- **Terminal:** owner is os `apps/terminal/terminal.spl`. It gains a transport
  seam (local command, ssh channel). `smux` stays the multiplexer. lib
  `src/app/terminal` is a different product and stays; its `rt_ssh_*` facade
  is out of scope (see D6).
- **Remote filesystem interface:** `RemoteFs` in lib
  `nogc_async_mut/remote_fs/` (section 4.4), reusing `FsError`, `FileStat`,
  `DirEntry` from `std.fs_driver`. FTP client (lib) and SFTP client (os)
  implement it as concrete classes. The explorer holds an `ExplorerBackend`
  enum (local VFS, SFTP, FTP) and dispatches with `match`, the pattern
  `mount_driver_dispatch.spl` already uses. Mounting a `RemoteFs` as an `FsDriver` in the kernel VFS is not
  planned: FTP cannot do positioned writes and a network mount inside the VFS
  service is a kernel-near risk with no user need yet.

### D5. Shared authentication, audit, limits, configuration

- **Accounts:** one store format and one verifier, `std.common.account`
  (pure: parse + Argon2id verify + authorized keys). sshd, ftpd and ssod login
  all use it. Passwords are never stored; default accounts do not exist; a
  server with an empty store refuses to start.
- **Throttle:** one `AuthThrottle` (per peer address and per account):
  doubling delay from 1 s, lock for 15 min after 10 failures in 10 min,
  constant work on unknown accounts.
- **Audit:** every server writes through `svc_audit` into `audit_chain`
  (hash-chained, fsync per entry by default) with one event shape.
- **Limits:** `ServerLifecycleQuota` plus `SvcLimits` (per-peer connections,
  pre-auth deadline, idle timeout, max frame bytes, max auth attempts).
- **Config:** one SDN file per service, loaded by `svc_config_load`, unknown
  keys are errors. Same key names in every service: `listen`, `tls`, `limits`,
  `auth`, `audit`, `state_dir`. Hosted default `/etc/simple/<svc>.sdn`,
  overridable with `--config`.
- **SSO-backed login** (ssod-issued SSH certificates for sshd, bearer for
  ftpd) is L14; local accounts come first because they have no ssod
  dependency and close the worst holes now.

### D6. No new repository

simple-os owns OS apps and services; simple owns `src/lib` and `src/app`
daemons. Every component fits one of them, and a third repository would need
its own SDK resolution and CI for code that is a pure stdlib consumer.
Moving the SSH protocol from os `apps/sshd` into `std` (which would also let
`rt_ssh_*` be re-backed) is deliberately not done in this plan: it is a 13k-line
move across repositories with a second crypto tree (`os.crypto` vs
`std.common.crypto`) to reconcile, and no test in section 6 needs it.

### D7. Cross-repo order

- simple-os does **not** pin the lib. `package.sdn` `donor_commit` /
  `tested_sdk` have no reader; CI checks out `ormastes/simple` at floating
  `release/1.0.0` (`.github/workflows/ci.yml:33-35`, `SIMPLE_LIB` at `:149`)
  and downloads the newest attested RC binary.
- Therefore: a lib change is visible to os CI the moment it merges. Lib
  changes are **additive**; a rename keeps an `export use` facade until the os
  side has moved. Lib PR lands first, os PR second, then os `package.sdn`
  `donor_commit` is bumped as a record.
- Lib code used by os lanes must parse on the newest attested RC binary, not
  only on the seed.
- os lanes test against unreleased lib with
  `SIMPLE_LIB=<lib lane worktree>/src` and the lib lane's branch checked out
  there. The lib lane publishes its branch name in the status board.

## 4. Interfaces between lanes

Frozen here so lanes can work in parallel. A lane that needs a change edits
this section first and notes it in the log.

### 4.1 Service pump (L1) — `std.nogc_async_mut.net_service.pump`

```simple
pub enum SvcAction:
    Send(data: [u8])
    Close(reason: text)
    Listen(addr: text, kind: i64)            # extra listener, e.g. FTP passive port
    Connect(addr: text, kind: i64, timeout_ms: i64)
    CloseListener(listener_id: i64)
    SetDeadline(at_ms: i64)                  # 0 clears
    PauseRead(paused: bool)                  # backpressure

pub struct SvcPeer:
    conn_id: i64
    listener_id: i64
    kind: i64
    peer_addr: text
    local_addr: text
    opened_ms: i64

trait ServiceSession:
    me on_open(peer: SvcPeer, now_ms: i64) -> [SvcAction]
    me on_bytes(data: [u8], now_ms: i64) -> [SvcAction]
    me on_sent(bytes: i64, queued: i64, now_ms: i64) -> [SvcAction]
    me on_deadline(now_ms: i64) -> [SvcAction]
    me on_child(event: SvcChildEvent, now_ms: i64) -> [SvcAction]
    me on_close(reason: text, now_ms: i64)

pub struct SvcChildEvent:
    kind: i64
    listener_id: i64
    conn_id: i64                             # -1 when a Listen/Connect failed
    error: text

pub class ServicePump<S: ServiceSession>:
    static fn new(service_id: text, limits: SvcLimits, lifecycle: ServerLifecycleV1,
                  new_session: fn(SvcPeer) -> S) -> ServicePump<S>
    me listen(addr: text, kind: i64) -> Result<i64, text>
    me run_once(max_events: i64, timeout_ms: i64) -> Result<i64, text>
    me run_until_drained() -> Result<ServerLifecycleReceipt, text>
    me begin_drain()
    fn active_connections() -> i64
    fn receipt() -> ServerLifecycleReceipt
```

Rules: no trait-typed values are stored or returned. The house pattern is
static dispatch (`DriverInstance` enum + `match` in
`fs_driver/mount_driver_dispatch.spl`; function values in
`http_server/handler.spl:55-56`), so the pump is generic over one session type
`S` and takes a function value as factory. A service with several connection
kinds (FTP control and data) makes `S` one class that branches on
`SvcPeer.kind`. A child connection opened through `Listen`/`Connect` is
announced to the requesting session through `on_child` and gets its own `S`
from `new_session` with that `kind`; the pump enforces `SvcLimits` before `on_open`;
`run_once` is the hook for a combined multi-service boot loop on SimpleOS.

### 4.1b Password checks — `std.nogc_async_mut.net_service.password_pool`

An Argon2id check in the pump would stop every other client, so child
processes do it. The header of the module is the interface; in short:

```simple
fn main() -> i64:
    if password_worker_if_asked(cli_get_args()): return 0   # first line
    ...
    pump.check_passwords_with(PasswordPoolConfig(workers: 0, memory_mib: 512,
        waiting_per_worker: 4, deadline_ms: 5000,
        run_as: Some(credential), service_uid: Some(credential.uid)), late)?
    pump.listen(...)?            # then privdrop_self_v1

SvcAction.CheckPassword(job, verifier, password)      # "" = unknown name, no password, disabled
on_password(job, answer, now_ms) -> [SvcAction]
late(conn_id, job, answer, now_ms)                    # the connection has ended
```

| Answer | Meaning | To the client | Throttle |
|---|---|---|---|
| Match, NoMatch | checked | success, failure | `record` |
| Damaged | the record cannot be read; the audit log says so | failure, as NoMatch | `record`, as NoMatch |
| Busy | the queue is full, the address has its quarter of the places (an IPv6 /64 is one address), or the client is gone | temporary failure | `release` |
| Unavailable | no worker runs, or no pool | temporary failure | `release` |
| WorkerEnded | the worker ended or was late during this check | temporary failure | `record_cancelled`: one failure for the address, none for the account |
| NoResult | the service itself ends, before or during the check | temporary failure | none |

- Exactly one answer per check. Until `on_close` it goes to `on_password`, also
  while the connection closes; afterwards to `late`, a function of the service.
  `conn_id` is never used twice, so a job number is unique per connection only.
- A started check is finished and counts although the client has hung up:
  otherwise a client could try passwords at any rate and leave before each
  answer. One that still waits when its connection ends is not started any
  more: Busy at once, and its place is free. While a check waits, a reset or an
  error of the connection ends it. The end of the client's input does not: that
  may be a half close, so the check keeps its place, runs and counts.
- The pump never waits for a worker to end. It sends SIGKILL, starts the next
  one when it is due (250 ms and more), and asks for the old one in each event.
  There are at most two processes for one place.
- A drain waits for started checks, at most `drain_timeout_ms`; what is still
  open then gets NoResult, started or not.
- A session that answers Busy, Unavailable or NoResult with the next check
  loses its client (`password_check_repeated`): it would be refused again at
  once, and the pump would never wait.
- `late` may change the state of the service, but must not hold the pump. A
  late NoMatch is a `record(.., false, ..)`; a late Match records nothing.
- The worker checks with `password_policy_login_v1`; a service cannot choose a
  cheaper cost. It reads the verifier of the accounts file. Each check runs in
  an event scope: without it a worker grew by 11 KB per check.
- Native build: with the runtime bundle `core-c-bootstrap` one program has the
  pool and the TLS client. The default bundle of rc.78 has the pool, but not the
  TLS client.
- Nothing is read from the client until the answer; a client that has finished
  sending still gets it.
- The login deadline goes on. A check takes at most `deadline_ms`, a queued one
  up to `(waiting_per_worker + 1) * deadline_ms` (25 s by default): a service
  with a shorter `preauth_deadline_ms` can close a client that still waits.
- The pool wipes the password it is given. The session's own input buffer is
  the session's to wipe.
- A worker is this program started again with the one argument
  `--simple-worker`. It has descriptors 0-3 only (three times `/dev/null` and
  its socket), an empty environment, `run_as` as identity, its own session and
  160 MiB of address space; it ends with the service; it enters a seccomp
  jail before it reads: a system call outside the list ends it, and the audit
  log says so (`action=password_worker`). A worker started again after the
  service gave up root has the service's own identity, in the same jail and not
  dumpable; a root helper that stays alive would be the larger target.
- Linux only. Elsewhere, on the seed's Rust runtime and on SimpleOS (until two
  ring-3 programs run at once) the pool does not start: every check is
  Unavailable, keys and sessions go on working.
- Proof: `test/03_system/net_service/password_pool.shs`.

### 4.2 Policy (L1) — `std.nogc_async_mut.net_service.policy`

```simple
pub struct SvcLimits:
    max_connections: i64
    max_connections_per_peer: i64
    preauth_deadline_ms: i64
    idle_timeout_ms: i64
    max_frame_bytes: i64
    max_auth_attempts: i64
    max_send_queue_bytes: i64

pub fn svc_limits_default() -> SvcLimits

pub class AuthThrottle:
    static fn new(max_failures: i64, window_ms: i64, lock_ms: i64) -> AuthThrottle
    fn delay_ms(client_key: text, account: text, now_ms: i64) -> i64     # 0 = may try now, -1 = locked
    me record(client_key: text, account: text, success: bool, now_ms: i64)

pub struct SvcAuditEvent:
    service: text
    peer_addr: text
    principal: text
    action: text                              # "auth", "open", "read", "write", "delete", "rename", "admin", "close"
    target: text
    outcome: text                             # "ok", "denied", "error"
    reason: text

pub fn svc_audit_open(path: text, fsync_each: bool) -> Result<(), text>
pub fn svc_audit(event: SvcAuditEvent, now_ms: i64)

pub struct SvcConfig:
    listen: [text]
    tls_cert_path: text
    tls_key_path: text
    tls_required: bool
    allow_cleartext: bool
    limits: SvcLimits
    account_store_path: text
    audit_path: text
    state_dir: text
    extra: Dict<text, text>                   # service-specific keys, validated by the service

pub fn svc_config_load(path: text, allowed_extra: [text]) -> Result<SvcConfig, text>
```

### 4.3 Accounts (L2 step a) — `std.common.account`

```simple
pub struct AccountRecord:
    name: text
    password_verifier: text                   # "argon2id$m=..,t=..,p=..$<salt b64>$<hash b64>" or "" (no password)
    authorized_keys: [[u8]]                   # SSH public key blobs
    home: text                                # jail root for SFTP/FTP
    roles: [text]
    disabled: bool

pub struct AccountStore:
    records: [AccountRecord]

pub fn account_store_parse(sdn: text) -> Result<AccountStore, text>
pub fn account_store_render(store: AccountStore) -> text
pub fn account_find(store: AccountStore, name: text) -> AccountRecord?
pub fn account_password_verifier_new(password: [u8], salt: [u8]) -> text
pub fn account_verify_password(store: AccountStore, name: text, password: [u8]) -> bool
pub fn account_key_authorized(store: AccountStore, name: text, key_blob: [u8]) -> bool
```

`account_verify_password` does one full Argon2id computation whether or not the
account exists and compares in constant time. File I/O (0600 check, load) is
the caller's: `net_service.policy` on hosted, VFS on SimpleOS.

### 4.4 Remote filesystem (L4) — `std.nogc_async_mut.remote_fs.remote_fs`

```simple
# One client object behind function values; callers write fs.list(path).
pub struct RemoteFs:
    scheme: text                              # "sftp" | "ftp" | "ftps"
    is_connected: fn() -> bool
    list: fn(text) -> Result<RemoteListing, FsError>            # entries: [DirEntry], skipped: i64
    stat: fn(text) -> Result<FileStat, FsError>
    read_range: fn(text, i64, i64) -> Result<[u8], FsError>     # path, offset, max_bytes; [] = confirmed end
    write_begin: fn(text, i64, bool) -> Result<i64, FsError>    # path, offset, truncate -> transfer
    write_chunk: fn(i64, [u8]) -> Result<(), FsError>
    write_end: fn(i64, bool) -> Result<(), FsError>             # transfer, commit; Err when abandoned bytes stay
    mkdir: fn(text) -> Result<(), FsError>
    remove: fn(text, bool) -> Result<(), FsError>               # path, is_dir
    rename: fn(text, text) -> Result<(), FsError>               # from, to
    close: fn() -> ()

pub fn remote_path_normalize(base: text, path: text) -> Result<text, FsError>
pub fn remote_stat(is_dir: bool, size: i64, mtime_us: i64, permissions: i64) -> FileStat   # negative = unknown
pub fn remote_stat_is_dir(stat: FileStat) -> bool
pub fn remote_display_name(name: text) -> text                          # for the user only: "<U+202E>" for such characters
pub fn remote_local_name(remote_path: text) -> Result<text, text>       # name for a local file; refuses separators and drives

# std.nogc_async_mut.remote_fs.conformance: the failures, empty = conforming
pub fn remote_fs_conformance(fs: RemoteFs, scratch_dir: text) -> [text]
```

`RemoteFs` is a struct, not a trait: rc.78 cannot call a trait method on a
bounded type parameter (step 0c). An implementation is a class (`FtpRemoteFs`
in lib, `SftpRemoteFs` in os) with a method per field and
`me remote() -> RemoteFs`; every implementation runs the conformance suite
against a real peer. A consumer may store `RemoteFs` values of different
back ends side by side (4.8). With `truncate` at offset 0 an existing file is
replaced only by a successful `write_end(_, true)`; every failure leaves it as it
was, and the conformance suite checks that. A stalled peer is `FsError.Transient(code: 110)`.

Names in a listing are the server's text. Operations take them as they are; a
user interface (L10) shows `remote_display_name(name)`, saves under
`remote_local_name(path)`, and tells the user when `skipped` is not 0.

`remote_path_normalize` is the single path-escape check for clients and for the
ftpd jail: it rejects NUL, resolves `.`/`..`, and fails if the result leaves
`base`.

### 4.5 FTP (L4, L5) — `std.common.ftp`, `std.nogc_async_mut.ftp`

```simple
# common/ftp (pure, no socket types): reply, command, data_addr, listing, path, wire_text, codes
pub struct FtpReply:
    code: i64
    lines: [text]
pub fn ftp_reply_parse(buffer: [u8]) -> Result<(FtpReply, i64)?, text>   # None = need more bytes; i64 = bytes consumed
pub class FtpReplyReader                                                # push(byte) -> over?; for replies arriving in pieces
pub class FtpLineBuffer                                                 # one line at a time in fixed storage
pub fn ftp_reply_render(reply: FtpReply) -> [u8]
pub fn ftp_command_parse(line: [u8]) -> Result<(text, text), text>      # (VERB, argument); rejects > 4096 bytes, NUL, bare CR/LF
pub fn ftp_command_render(verb: text, argument: text) -> Result<[u8], text>
pub fn ftp_data_addr_admitted(control_peer: text, requested: text) -> bool   # same host, port >= 1024

# nogc_async_mut/ftp: passive, binary; the server chooses only the data port
pub class FtpClient:
    static fn connect(addr: text, timeout_ms: i64) -> Result<FtpClient, FsError>
    me login(user: text, password: text) -> Result<(), FsError>
    me start_tls(trust: TlsConfig) -> Result<(), FsError>               # L9, not built yet
    fn features() -> [text]
    fn last_error() -> text                                             # printable reason of the last failure
    me list(path: text) -> Result<FtpListing, FsError>                  # entries: [FtpListEntry], skipped: i64
    me retrieve_open(path: text, offset: i64) -> Result<(), FsError>    # then retrieve_read(max) until []
    me store_open(path: text, offset: i64) -> Result<(), FsError>       # then store_write(data), store_finish()
    me store_abort() -> Result<(), FsError>                             # ABOR; the caller deletes what the server kept
pub class FtpUpload:                                                    # the one upload path; the old file survives every failure
    static fn open(client: FtpClient, path: text, offset: i64, truncate: bool) -> Result<FtpUpload, FsError>
    static fn append(client: FtpClient, path: text) -> Result<FtpUpload, FsError>
    me write(data: [u8]) -> Result<(), FsError>                         # then finish() or abandon()
# Limits: reply 64 KiB and 1024 lines; listing 8 MiB, 65536 lines and ten timeouts; a transfer
# fails after one timeout without progress or below 1 KiB/s averaged over one timeout.
pub class FtpRemoteFs:
    static fn new(client: FtpClient) -> FtpRemoteFs
    me remote() -> RemoteFs

pub class FtpConn:                                                      # implements ServiceSession (control and data kinds)
    static fn new(peer: SvcPeer, shared: FtpServerShared) -> FtpConn
pub class FtpServerShared:
    static fn new(config: SvcConfig, accounts: AccountStore, throttle: AuthThrottle) -> FtpServerShared
pub fn ftpd_pump(shared: FtpServerShared, lifecycle: ServerLifecycleV1) -> ServicePump<FtpConn>
```

### 4.6 SFTP client (L8) — os `os.apps.ssh_client.sftp`

```simple
pub class SftpRemoteFs:                                                 # implements RemoteFs
    static fn open(session: SshClientSession) -> Result<SftpRemoteFs, FsError>
```

### 4.7 ssod (L2, L6) — `std.nogc_sync_mut.security.ssod`

```simple
pub class SsodKeystoreV1:
    static fn create(path: text, passphrase: [u8]) -> Result<SsodKeystoreV1, text>
    static fn open(path: text, passphrase: [u8]) -> Result<SsodKeystoreV1, text>
    fn oidc_seed() -> [u8]
    fn ssh_user_ca_seed() -> [u8]
    fn ssh_host_ca_seed() -> [u8]
    fn trust_seed() -> [u8]
    me wipe()

pub fn ssod_secret_token_v1() -> Result<text, text>                     # 32 CSPRNG bytes, base64url; Err when entropy is unavailable
pub fn ssod_secret_digest_v1(token: text) -> text

pub class SsodLoginSessionsV1:
    me login_password(accounts: AccountStore, throttle: AuthThrottle, name: text, password: [u8], peer_addr: text, now_ms: i64) -> Result<text, text>
    fn principal_for_cookie(cookie: text, now_ms: i64) -> PrincipalId?
    me logout(cookie: text)

# Served through ServicePump.new_with_keep + HttpRequestParser (HttpServer is out:
# single-owner state and native per-request memory growth). See src/app/ssod/http_front.spl.
```

`SsodServerV1.authorize_pkce` loses its `principal_id` parameter's trust: the
HTTP layer passes the principal resolved from the login cookie.

### 4.8 Explorer and terminal (L10, L11) — os

```simple
pub enum ExplorerBackend:                    # match-dispatched in apps/file_explorer/remote_dispatch.spl
    Local
    Sftp(fs: SftpRemoteFs)
    Ftp(fs: FtpRemoteFs)

pub struct ExplorerLocation:
    backend_id: i64                          # index into the app's backend table
    label: text
    path: text

pub enum TerminalLink:                       # match-dispatched in apps/terminal
    LocalCommand(state: TerminalLocalLink)
    Ssh(state: SshTerminalTransport)

trait TerminalTransport:                     # static contract for both link states
    me write(data: [u8]) -> Result<(), text>
    me poll(max_bytes: i64) -> Result<[u8], text>
    me resize(cols: i64, rows: i64)
    fn is_open() -> bool
    me close()
```

## 5. Lanes

Common rules for every lane:

- Inner loop: seed specs (`bin/local/simple test <one spec>`),
  one run at a time, under an 8 GB cgroup.
- Exit evidence: an rc.78 **native binary** talking to an independent peer.
  Recipe (cwd = lane worktree; the entry file must be under `test/`, `src/` or
  `examples/10_tooling/`): `SIMPLE_CACHE_SCOPE=<lane> SIMPLE_BOOTSTRAP=1
  systemd-run --user --scope -q -p MemoryMax=10G
  $HOME/.cache/simple-rc78/x/bin/simple native-build --source src/lib
  --entry-closure --entry <file> -o <out>` (cold build measured at 396 s,
  2.6 GB).
- Interop drivers are `.shs` scripts next to the spec that owns them (not in
  `scripts/check/`). They launch host tools only; no `.py` file is committed.
- New files go into new directories of at most 10 files. Fences are disjoint;
  a file not listed is not yours.
- First commit of a lane is the failing spec.

### Wave 1 (start now, in parallel)

**L1 BASE — lib — hard (runtime-near)**

- Fence: `src/lib/nogc_async_mut/net_service/**` (new),
  `test/01_unit/lib/nogc_async_mut/net_service/**` (new),
  `test/03_system/net_service/**` (new).
- Step 0 (before any design work, because nothing downstream is safe without
  it): `test/03_system/net_service/iodriver_echo_main.spl`, an echo server
  written directly on `IoDriver` (`submit_accept`, `submit_recv`,
  `submit_send_bytes`, `submit_timeout`), built native with rc.78. Pass = two
  `nc` clients held open at once both get their bytes back and an idle third
  does not stall them. If the event loop is unbound or the build fails, stop
  and report: the fallback is a blocking `accept_timeout` round-robin pump on
  `TcpListener`, which the measured echo build already proves.
- Step 0b: the same for `HttpServer` (hello handler, 2 workers) — decides
  whether L6 may start.
- Step 0c: the echo rewritten as `ServicePump<EchoSession>` with a function
  value factory, built native. This proves the generic-class + trait-bound +
  function-value shape of 4.1 compiles and runs on rc.78 before other lanes
  code against it. If it does not, L1 changes 4.1 to a non-generic pump that
  calls plain function values and announces it in the log.
- First failing spec: `pump_limits_spec.spl` — a fake session and an in-memory
  driver stub; expects the 3rd connection from one peer to be refused when
  `max_connections_per_peer` is 2, and `on_deadline` to fire at
  `preauth_deadline_ms`.
- Deliverables: 4.1 and 4.2.
- Exit: native `pump_echo_main` passes the limits tests of section 6.1 against
  `nc`; throttle, audit-chain verify and config unknown-key specs green on the
  seed.
- Depends on: nothing.

**L2 SSOD-SEC — lib — hard (security/crypto)**

- Fence: `src/lib/common/account/**` (new),
  `src/lib/nogc_sync_mut/security/ssod/**`, `src/lib/nogc_sync_mut/security/sso/**`,
  `src/app/ssod/**`, `test/01_unit/lib/common/account/**` (new),
  `test/01_unit/lib/security/ssod_hardening/**` (new),
  `test/03_system/ssod/**` (new). Do not touch
  `security/validation/url_validator*` (another session is in it).
- Step a (first, small, others wait on it): `std.common.account` (4.3) with
  its spec; publish the branch name.
- First failing spec: `ssod_authorize_requires_login_spec.spl` —
  `POST /oauth2/authorize` with a body `principal_id` and no login cookie must
  be 401 and must create no session; two codes issued at the same second for
  the same client and principal must differ and must not equal
  `sha256("authcode|...")` of any counter value 0..1000.
- Deliverables: keystore, CSPRNG secrets stored as digests, login sessions,
  admin scope on revoke/enrol/client endpoints, durable store on the embedded
  engine, `ssod init`, removal of `_deterministic_seed` from the app.
- Exit: section 6.4 items marked L2, on a native `ssod` binary (still on the
  current loopback loop; the HTTP front is L6).
- Depends on: nothing.

**L3 SSHD-SEC — os — hard (security)**

- Fence: os `apps/sshd/ssh_auth.spl`, `apps/sshd/ssh_session_auth.spl`,
  `apps/sshd/sshd.spl` (credential provider, start refusal, SFTP publish flag
  at `:707-711` only; the accept loop belongs to L12),
  `apps/sshd/ssh_sftp_v3.spl`, `apps/sshd/ssh_sftp_namespace_v3.spl`,
  `apps/sshd/host_key_loader.spl`, `apps/sshd/account/**` (new),
  the callers of the default-account builder
  (`arch/x86_64/ssh_system_test_entry.spl`, `arch/x86_64/ssh_unit_entry.spl`,
  their copies under `examples/simple_os/arch/x86_64/`,
  `test/03_system/os/os_ssh_spec.spl`,
  `test/02_integration/os/apps/sshd/sshd_production_packet_transcript_spec.spl`,
  `test/01_unit/os/apps/sshd/ssh_auth_password_spec.spl`),
  `test/01_unit/os/apps/sshd/account/**` (new),
  `test/03_system/os/sshd_hardening/**` (new).
- Step 0: run the existing QEMU OpenSSH login spec
  (`test/03_system/os/ssh_live_login_in_qemu_spec.spl`) unchanged and record
  whether it passes on this host, how long the image build takes, and whether
  it boots from pflash firmware. Exit tests reuse that harness. If it cannot
  run here (os-repo image builds are unmeasured), L3 still lands on seed specs
  plus the packet-transcript integration spec, and its board row says "QEMU
  OpenSSH exit not run" until L7 measures the image path.
- The default-account builder moves out of the product module into a test
  fixture with generated per-run credentials; the test entries keep working
  through that fixture.
- First failing spec: `sshd_no_default_accounts_spec.spl` — a daemon built
  with no account store must refuse to start; `root`/`simpleos` and
  `user`/`password` must fail; the user database must hold no password text.
- Deliverables: `SshUserDb` backed by `std.common.account` (Argon2id
  verifiers, authorized keys, home); `sshd_create_default_users` deleted;
  pre-auth deadline and attempt budget wired to the account-level counters;
  per-principal SFTP root with symlink-escape refusal, then SFTP published;
  host key loaded from persistent storage and stable across reboot.
- Exit: section 6.2 items marked L3 with OpenSSH 9.6 against sshd in QEMU.
- Depends on: L2 step a (codes against 4.3 until it lands, then
  `SIMPLE_LIB=<L2 worktree>/src`).

### Wave 2

**L4 FTP-CORE — lib — routine**

- Fence: `src/lib/common/ftp/**` (new), `src/lib/nogc_async_mut/ftp/client*.spl`
  and `ftp/remote_fs_ftp.spl` (new dir), `src/lib/nogc_async_mut/remote_fs/**`
  (new), `src/lib/nogc_sync_mut/ftp_utils.spl`, `src/lib/nogc_async_mut/ftp_utils.spl`,
  all `ftp_sffi.spl`/`ftp_ffi.spl` files, the FTP export lines of
  `src/lib/nogc_sync_mut/io/__init__.spl:126-129`,
  `test/01_unit/app/io/legacy_ffi_facades_spec.spl`,
  `test/01_unit/lib/ftp_find_option_divergence_spec.spl`,
  `test/01_unit/lib/nogc_async_mut/ftp_utils_spec.spl`, `src/app/ftp/**` (new),
  `scripts/check/unbacked_extern_baseline.txt` (the `rt_ftp_` rows only),
  `test/01_unit/lib/common/ftp/**`, `test/03_system/ftp_client/**` (new).
- First failing spec: `ftp_reply_parse_spec.spl` — multi-line reply split
  across reads, a 4097-byte line rejected, `227` with out-of-range octets
  rejected.
- Exit: section 6.3 client items against Twisted; `ftp_sffi` public functions
  work with no `rt_ftp_*`; unbacked-extern ratchet green with 25 fewer rows.
- Depends on: L1 step 0 only (client engine is sans-I/O with a blocking
  driver; the pump is not required).

**L5 FTPD — lib — hard (security)**

- Fence: `src/lib/nogc_async_mut/ftp/server*.spl`, `ftp/data_channel.spl`,
  `src/app/ftpd/**` (new), `test/01_unit/lib/nogc_async_mut/ftp_server/**`
  (new), `test/03_system/ftpd/**` (new).
- First failing spec: `ftpd_bounce_spec.spl` — `PORT` naming an address other
  than the control peer gets 501 and no connect is attempted; `PORT` to port
  22 gets 501; a passive connection from a different address is closed and
  the transfer fails with 425.
- Exit: section 6.3 server items against tnftp and busybox.
- Depends on: L1, L2 step a, L4. L4's first PR is `common/ftp` alone (pure,
  small); L5 starts when that PR is up and uses it through
  `SIMPLE_LIB=<L4 worktree>/src` until it merges.

**L6 SSOD-HTTP — lib — hard (security)**

- Fence: `src/app/ssod/**` (after L2 merges),
  `src/lib/nogc_sync_mut/security/ssod/http_front/**` (new),
  `test/03_system/ssod_http/**` (new). No edits inside `http_server/`; a gap
  there is filed and fixed in its own PR.
- First failing spec: `ssod_http_front_spec.spl` — a 70 KB header block gets
  431, a slow partial request is closed at the pre-auth deadline, the status
  line carries the real reason phrase, `/oauth2/token` accepts form encoding.
- Exit: section 6.4 items marked L6.
- Depends on: L1 (step 0b and policy), L2.

### Wave 3

**L7 OS-NET — os — hard (kernel-near).** Fence: os `kernel/net/tcp_shim.spl`,
`kernel/net/driver_shim_state.spl`, `crypto/entropy.spl` (binding
`rt_random_hex` to `crypto_entropy_bytes`; today no os definition was found),
`apps/ftpd/**` (new), `services/ssod/**` (new), their tests. Step 0: measure
an os-repo image build and pflash boot with
`SIMPLE_LIB=<lib worktree>/src` (unproven for image builds). First failing
spec: a freestanding closure that imports `IoDriver` must link (today
`rt_event_loop_create` and `rt_io_tcp_write_bytes` are undefined). Exit: the
L1 pump echo and ftpd run in SimpleOS under OVMF pflash with a host client
through QEMU user networking; two clients at once. Depends on: L1, L5.

**L8 SFTP-CLIENT — os — routine+.** Fence: os `apps/ssh_client/sftp/**` (new),
tests. Step 0: native rc.78 build of the existing ssh client from the os repo
against host `sshd` on a high port (os-repo native builds are unmeasured).
First failing spec: SFTP v3 `INIT`/`VERSION` and a `READDIR` reply decoded from
a transcript captured from OpenSSH `sftp-server`. Exit: section 6.2 client
items. Depends on: L4 (trait file).

**L9 TLS-FTPS — lib — hard (crypto).** Fence: `src/lib/nogc_async_mut/ftp/tls*.spl`,
`test/03_system/tls_interop/**` (new), `test/03_system/ftps/**` (new). No
edits to `io/tls*.spl` or `tls/` without filing the defect first. Step 0:
native HttpServer with TLS answers `openssl s_client` (TLS 1.3, then 1.2).
First failing spec: `AUTH TLS` then `USER` over cleartext is refused with 534
when `tls_required`. Exit: section 6.3 TLS items; then ssod's loopback-only
gate is lifted in a follow-up PR by L6's owner. Depends on: L5.

### Wave 4

**L10 EXPLORER — os — routine.** Fence: os `apps/file_explorer/**`,
`apps/file_manager/**` (deletion), `apps/mod.spl`, and only the lines naming
the two apps in: `services/launcher/launcher_registry.spl`,
`services/launcher/launcher.spl`, `packages/os_packages.spl`,
`kernel/loader/{app_registry,disk_launch_manifest,builtin_binary_registry,seeded_app_registry}.spl`,
`kernel/ipc/syscall_process.spl`, `desktop/{shell,shell_types,shell_ui_builders,app_manifest}.spl`,
`desktop/_DesktopShell/shell_input_methods.spl`, `apps/drawer/drawer_app.spl`,
`desktop_qemu_contract.spl`, `arch/x86_64/desktop_e2e_entry.spl` and its
`examples/simple_os` copy, `_QemuRunner/scenario_exec.spl`,
`drivers/desktop_driver_summary.spl`, plus the launcher, loader and wm-tools
specs that assert those names. Compositor files are read-only for this lane.
Step 0: list every reference again (25 files outside the two app directories
at `26466c0`) and post the list before editing. First failing spec: launching
`/sys/apps/file_manager` opens the explorer; an explorer on a fake `RemoteFs`
lists, renames, uploads and shows a typed error on disconnect. Exit: section
6.5. Depends on: L4, L8.

**L11 TERMINAL — os — routine.** Fence: os `apps/terminal/**`,
`apps/ssh_client/ssh_terminal_transport.spl` (new), specs. First failing spec:
the emulator fed through a fake `TerminalTransport` renders a recorded
`vim`-style transcript and sends a resize. Exit: section 6.6. Depends on: L8
step 0.

**L12 SSHD-PUMP — os — hard (compiler-near).** Fence: os `apps/sshd/sshd.spl`
(after L3 has merged), `apps/sshd/ssh_session.spl`,
`apps/sshd/ssh_session_lifecycle.spl`, `apps/sshd/ssh_session_channel.spl`,
`apps/sshd/ssh_session_helpers.spl`, `apps/sshd/ssh_server_transport_send.spl`,
`apps/sshd/ssh_recv_ring.spl`. Not `ssh_session_auth.spl` (L3).
First failing spec: with one idle unauthenticated client connected, a second
client completes login (today it waits forever). Notes: `sshd.spl:817-821`
records that pushing a session into `self.sessions` before `run()` corrupts
the instance on the current runtime; that codegen defect is fixed or filed
before this lane proceeds. Depends on: L7.

### Wave 5

Fences for wave 5 are set when wave 3 ends, because both lanes sit on files
earlier lanes still own.

**L13 SSECD-IPC — lib — hard (security).** Fence: `src/app/ssecd/**`,
`src/lib/nogc_sync_mut/security/broker/**`,
`test/03_system/ssecd/**` (new). Work: local-socket listener on the pump with
kernel peer-credential check; all providers in `security/providers/`
registered by platform; the ssod keystore key held by ssecd instead of a
passphrase. First failing spec: a native `ssecd serve` refuses a client whose
peer uid differs from the configured owner and answers `status` to the owner.
Exit: section 6.7. Depends on: L1, and on whether the pump can listen on a
local socket (unknown; L13 step 0).

**L14 SSO-LOGIN — lib+os — hard (security).** Fence: os
`apps/sshd/account/**`, lib `nogc_async_mut/ftp/server_auth.spl`,
`security/ssod/http_front/**`. Work: sshd trusts the ssod user CA from the
trust bundle and honours the KRL; ftpd accepts an ssod access token as
password; revocation closes live sessions. First failing spec: an OpenSSH
client holding a certificate signed by the ssod user CA logs in, and is
refused after its serial is in the KRL. Depends on: L3, L5, L6.

## 6. Production level, as tests

Every item is a test with a named peer. "native" = rc.78 native binary on the
host; "QEMU" = SimpleOS under pflash firmware, never `-kernel`.

### 6.1 Service base (L1; native, peer `nc`)

- Two concurrent clients served; an idle client does not delay another.
- Connection 3 from one address refused when the per-peer cap is 2; connection
  N+1 refused at `max_connections`; both leave an audit entry.
- A client that sends nothing is closed at `preauth_deadline_ms` (+/- 1 s); an
  established idle one at `idle_timeout_ms`.
- A frame over `max_frame_bytes` closes the connection; RSS after 1000 such
  attempts is within 10 % of the start.
- A peer that never reads: the send queue stops at `max_send_queue_bytes`.
- Drain: `begin_drain` stops accepts, lets an open transfer finish, exits
  within `drain_timeout_ms`, receipt says `Closed`.
- Audit file passes `audit_chain_verify`; a flipped byte makes it fail.
- Config with an unknown key is rejected with the key name.

### 6.2 SSH and SFTP (peer OpenSSH 9.6; server in QEMU, client native)

- L3: `ssh` login with an ed25519 key and with a password (Argon2id verifier);
  wrong key, wrong password, disabled account and unknown account all fail,
  the last two in the same time +/- 20 %.
- L3: no account store means no listener. The two former default logins fail.
- L3: attempt 7 on one connection disconnects; 10 failures from one address
  lock it for the window; an unauthenticated client is dropped at the pre-auth
  deadline.
- L3: `sftp -b` put/get of a 0-byte, a 1-byte and a 64 MB file, checksums
  equal; `ls`, `rename`, `rm`, `mkdir`, `rmdir`.
- L3: path escape — `get ../../etc/x`, an absolute path outside home, and a
  symlink inside home pointing outside are all refused with
  `SSH_FX_PERMISSION_DENIED` and audited.
- L3: host key fingerprint identical across two boots (`ssh-keyscan`).
- L3: a rekey during a 64 MB transfer leaves the checksum equal.
- L12: second client logs in while a first sits idle before auth; 16 sessions
  at once; the 17th is refused.
- L8: native client logs in to host `sshd` (key and password); rejects a
  changed host key; SFTP list/get/put/rename/remove against OpenSSH
  `sftp-server`; `RemoteFs` conformance suite green.

### 6.3 FTP (client native vs Twisted; server native vs tnftp and busybox)

- L4: login, `PASV` list, get, put, rename, delete, mkdir against Twisted;
  wrong password reported as a typed error; a server that stalls mid-transfer
  times out; a truncated transfer (no 226) is an error, not a short file.
- L4: client refuses a `227` reply that names an address other than the
  control peer (uses the control peer address).
- L5: tnftp and busybox `ftpget`/`ftpput` round-trip 0-byte, 1-byte and 64 MB
  files with equal checksums; `REST` resume produces an equal file.
- L5: bounce and port-steal tests of the first failing spec; passive ports
  only from the configured range; an unused passive listener closes in 30 s.
- L5: path escape — `CWD ..` at the jail root stays at root; `RETR
  ../../x`, absolute paths outside home and a symlink leaving home get 550.
- L5: command line over 4096 bytes gets 500 and the session survives; NUL or a
  bare CR in a command is refused; commands before login get 530.
- L5: auth throttle and per-peer caps from 6.1 hold through the FTP session;
  anonymous is refused by default.
- L5: restart — kill ftpd mid-upload; after restart the partial file is absent
  or marked incomplete, never presented as complete.
- L9: `openssl s_client -starttls ftp` completes and shows the configured
  certificate; with `tls_required`, `USER` in cleartext gets 534 and a
  `PROT C` data transfer is refused; client `start_tls` rejects an untrusted
  certificate.

### 6.4 ssod (native; peers `openssl`, host HTTP clients)

- L2: `ssod serve` without a keystore exits non-zero. Two `ssod init` runs
  produce different public keys. A keystore opened with a wrong passphrase
  fails; a flipped byte in the keystore fails. No signing seed appears in the
  binary's strings or in the repo outside fixtures.
- L2: ID token signature verifies with `openssl pkeyutl -verify` against the
  key published in JWKS.
- L2: authorize without login is 401; a code is single use; a code or refresh
  token replay revokes the family; 1000 issued codes are all distinct and
  none is derivable from counter and time.
- L2: revoke, enrolment approval and client registration without
  `ssod.admin` are 403.
- L2: restart — a session, a refresh family and a revocation survive kill -9
  and restart; a refresh token consumed before the kill is refused after.
- L6: 10 wrong passwords lock the account for the window and are audited;
  request header block over 64 KB gets 431; body over 1 MB gets 413; a slow
  client is closed at the deadline; 200 concurrent idle connections do not
  block a token request.
- L6: discovery document and JWKS parse with an independent JSON tool and the
  issuer matches the configured URL.
- L6 (after L9): `openssl s_client` handshake succeeds; a non-loopback bind
  without TLS refuses to start.

### 6.5 File explorer (QEMU, plus seed specs on fakes)

- Launching the old file-manager identities opens the explorer; no
  `apps/file_manager` source remains.
- Local: 100+ entries, a Unicode name, empty versus unreadable directory.
- Remote, against sshd in a second QEMU or the host: connect, list, download,
  upload, rename, delete; server killed mid-listing shows an error and the
  window stays usable; a remote path cannot leave the connected root.

### 6.6 Terminal (QEMU)

- Local shell session unchanged. SSH session to host `sshd`: a full-screen
  program draws correctly, a resize reaches the remote pty (`stty size`), a
  dropped connection is reported and the tab closes cleanly, scrollback stays
  bounded.

### 6.7 ssecd (L13; native)

- A client with a different peer uid is refused and audited; the owner gets
  `status` and `providers`.
- A sign request for a key bound to another session is refused; a lease past
  its expiry is refused; `max_sessions` + 1 is refused.
- ssecd restart invalidates every outstanding handle (incarnation change).
- ssod starts with its keystore key from ssecd and fails closed when ssecd is
  down.

### 6.8 Mapping to the existing SimpleOS plans

| Existing item | Covered here by |
|---|---|
| F06 Connectivity (SSH and SFTP) | L3, L12, L8 |
| D01 Desktop (file manager, terminal) | L10, L11 |
| S12 Identity and shared services (Simple SSO, file sharing) | L2, L6, L13, L14; file sharing = L5 (FTP) only |
| S24 File and object services (NFS/SMB subset) | not covered; FTP/SFTP are not a substitute |
| S28 Enterprise identity (federation, cert lifecycle) | not covered beyond ssod key rotation |
| D25 Remote sessions | L11 covers the terminal only |
| SSO plan phases 0-5 | library kept; server qualification replaced by 6.4 and 6.7 |

## 7. What cannot be proved on this host

- **FTP client features beyond PASV/PORT against an independent server.**
  Twisted's FTP server has no EPSV, MLSD, REST or AUTH TLS. Those client paths
  are tested only against our own ftpd, whose same features are checked by
  tnftp/busybox/openssl. That is a transitive proof, not an independent one.
- **FTPS data-channel protection (`PROT P`) from an independent client.**
  tnftp and busybox do not speak TLS; lftp is not installed. `openssl
  s_client -starttls ftp` covers the control channel only.
- **An independent OIDC relying party against ssod.** No such client is
  available without committing non-Simple code. Token signatures and
  documents are checked with `openssl` and a JSON tool only.
- **Real board evidence.** The UNO Q lane is blocked on vendor boot-chain
  material (`agent_tasks/simpleos_server_execution_matrix.md`). All OS
  evidence here is QEMU with real firmware images, and x86_64 runs under TCG
  on an aarch64 host. Every OS lane states "board run not performed".
- **Constant-time behaviour and key zeroisation in generated code.** Timing
  tests in 6.2 are coarse; no side-channel tooling runs here (ptrace and perf
  are restricted).
- **Native rc.78 behaviour not yet measured:** IoDriver/event loop, threads,
  TLS, warm rebuild time, any build from the simple-os repo. L1 step 0/0b, L8
  step 0 and L9 step 0 exist to measure these first.
- **SimpleOS event loop.** Whether IoDriver's no-event-loop branch is fair
  enough on the netstack is unknown until L7 runs it.
- **Load figures.** The host is shared (load ~10); concurrency tests assert
  correctness under N clients, not throughput.
- **Generic pump shape on rc.78.** A generic class bounded by a trait with a
  function-value factory (4.1) is untested natively; L1 step 0c measures it.
- **os-repo builds and QEMU runs.** No image build, pflash boot or
  `SIMPLE_LIB` override for image builds has been measured in this effort;
  pflash images exist (`~/.local/share/qemu/edk2-{x86_64,aarch64}-code.fd`).
  L3 step 0 and L7 step 0 measure them.
- **Entropy on SimpleOS.** Hosted `rt_random_hex` reads `/dev/urandom`
  (`src/runtime/runtime_core_host_services.c:1634-1648`). No SimpleOS
  definition was found; ssod and the account tools must fail closed there
  until L7 binds it.
- **Plans not read in full:** SSO plan sections 2, 4.3 and 16; simple-os
  `doc/03_plan/{app,agent_tasks}`.
- **Unverified reads this plan relies on:** `PureDatabase.open(path)` gives
  crash-durable transactions (L2 must test kill -9 first and fall back to an
  fsynced journal if it does not); IoDriver's no-event-loop branch handles
  accept/recv/send (read only at `driver.spl:700-712`).

## 8. Progress log

| Date | Entry |
|---|---|
| 2026-12-22 | Plan written from `14a0779ff03` (lib) and `26466c0` (os). No lane started. Coordinator measured: rc.78 native build of a blocking TCP echo server works (396 s cold, 2.6 GB RSS); exit tests therefore use native binaries. |
| 2026-12-22 | Plan reviewed by the coordinator (ssod and sshd security claims checked in code). Wave 1 started: L1 `work/svc-base-20261222`, L2 `work/ssod-sec-20261222`, L3 `work/sshd-sec-20261222` (simple-os). No results yet. |
