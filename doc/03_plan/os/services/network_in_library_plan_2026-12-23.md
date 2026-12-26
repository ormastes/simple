# Network access logic in the Simple library: decision paper (L35, 2026-12-23)

Rule of the user: network access logic lives once, in the Simple library, for reuse.
Read at: ormastes/simple `origin/release/1.0.0` `d4ab010c2f5` (lib), simple-os `origin/main` `44db2ace`..`d10d704c`
(it moved while reading), L28 branch `47428990`, L8 `9667942a`, TLS engine `c92ee3e17c6`, RemoteFs steps `677ad5092ff`.
Nothing was built or run. "a/b" below means total lines / lines that are not comments, blanks or imports.
This paper supersedes D6 of the plan (SSH stays in simple-os); D1 (seam) and D7 (order across repositories) stay.

## 1. Inventory by function

Three trees hold network code: `src/lib` (lib), simple-os (os), and the frozen copy `src/os` inside ormastes/simple
(netstack 8,213, tls13 9,742, sshd 13,107, crypto 50,356, kernel/net 3,784 lines). The frozen copy is never edited; it is
not listed again below.

| Function | Implementations today | Users | Right one | Dies |
|---|---|---|---|---|
| connect | lib `nogc_sync_mut/io/tcp.spl` 912/680 (`TcpStream.connect_timeout`, blocks); `IoDriver.submit_connect` (`nogc_async_mut/io/driver.spl:553`, calls the blocking `rt_io_tcp_connect_timeout` inside poll); raw externs in `browser_engine/net/h1_client.spl`, `websocket_client.spl`, `redis/client.spl`, `qmp_client.spl`; os `kernel/net/tcp_shim.spl` 481 (backend), L28 "connect holds the stack for 30 s" | io.tcp: 75 files (32 lib, 36 app, 7 other); io.driver: 14 lib | new `net_service.client` on IoDriver, without blocking | private connects of browser_engine, redis, ftp, ssh_client |
| listen/accept | `net_service/pump.spl` 522 + `pump_core.spl` 645 (landed #19805); `nogc_async_mut/http_server` own workers on IoDriver; `nogc_sync_mut/net_server` 183; `net/pure_server.spl` 279 x2 (26 lines differ); `http_server/embedded.spl` (4 raw externs); `redis/server.spl` | pump: sshd, ftpd, ssod, ssecd lanes | `ServicePump` | net_server, pure_server (after their users moved) |
| read/write with deadline | pump (`SetDeadline`, pre-auth, idle); `TcpStream.set_read_deadline`; `ftp/client_channel.spl` 280 own timeouts; L8 `packet_stream.spl` over TcpStream | - | pump for servers, `net_service.client` for clients | per-client timeout code |
| resolve | `nogc_async_mut/dns` 1,553/1,188 (resolver on IoDriver, 351); `nogc_sync_mut/dns` 1,216 (sync twin, 859+/522- lines apart); `io/host_dns.spl` (`rt_dns_lookup`, blocks); os `tools/net/dns_tool.spl` 128 | async dns: 4 lib | async resolver as a step inside connect; wire format to `common/net` | sync twin's build/parse/wire copies; blocking lookup in steps |
| address parsing, limit keys | `common/net/addr.spl` 313, `peer_address.spl` 31, `host_name.spl` 124; `net_service/limits.spl` `svc_peer_host`; `http_server/connection.spl` (uses peer_address since `ee6d67bea31`) | addr: 18 files in ormastes/simple, 7 in simple-os | `common/net/{addr,peer_address}` | private host:port splitting anywhere else |
| TLS client | `io/tls_sffi.spl` 363 (`rt_tls_client_*`, OpenSSL, blocking); `io/tls_stream_client.spl` 40; `nogc_async_mut/io/{tls,tls_handshake,tls_io,tls12_gcm_record,tls_common}.spl` 1,355 (own handshake in Simple); `nogc_sync_mut/tls` 2,374/1,307 (message builders, used only by those five files and `tls_common_hooks`); the handshake's users are `http_server/worker_owner.spl` and `worker_wire.spl`; mirrors `nogc_async_mut/tls` (6 one-line files + ech 313), `gc_*/tls` 28 lines; os `tls13` 9,742 + `tls12` 828 behind `kernel/net/tls_shim.spl` 545 | tls_sffi: 8 files (6 app) | `TlsEngine` (`std.nogc_sync_mut.tls_engine`, bytes in, bytes out; approved, not landed) | lib handshake in Simple (3,729), `rt_tls_client_*`/`rt_tls_server_*` |
| TLS server | C runtime: stubs returning -1; TLS engine branch (new C code, 777 lines); os `tls13/server.spl` | ssod, FTPS | `TlsEngine` | - |
| certificate checks | lib `common/crypto/x509.spl` 392, `common/cert/x509_typed.spl` 515, `io/quic/quic_cert_verify.spl` 786, `tls/certificate.spl` 160, `tls/validation.spl` 70; OpenSSL inside the engine; os `tls13/_CertVerify` 1,873 (lost checks, L31) | - | Linux: OpenSSL in the engine. SimpleOS: `_CertVerify` after L31's repair | `tls/certificate.spl`, `tls/validation.spl` with the lib handshake |
| HTTP parser | `common/net/http_core.spl` 765 (23 importers); `nogc_sync_mut/http_server/parser` (9 importers, 4 in os); `nogc_sync_mut/http` 7,353 vs `nogc_async_mut/http` 7,319 (3,223+/3,257- apart: two diverged copies); `gc_async_mut/http` 4,412 (cut copy of async, 210 lines its own); os `http` 416, `kernel/net/http_route.spl` | - | `common/net/http_core` | later: one of the two http trees; not in this wave (not read deeply) |
| HTTP client | `io/http_client_core.spl` 289 (`rt_http_request`, 28 importers); `nogc_sync_mut/http_client` 1,386 (`bounded_endpoint_v1` 18 importers); `nogc_async_mut/http_client` 728 and `gc_async_mut/http_client` 744 (21 lines apart); `browser_engine/net/h1_client.spl` (8 raw externs); os `kernel/net/https_guest_client.spl` 156 | apps, caret, browser | API `http_client.bounded_*`, transport `net_service.client` | gc copy now (shim); `rt_http_request` and h1_client's sockets later |
| HTTP server | `nogc_async_mut/http_server` 14,352 (production, L17); `nogc_sync_mut/http_server` 5,117 (types: 29 importers, os uses it); `gc_async_mut/http_server` 1,627 | ssod, web_service (os) | async server; its session on the pump (`work/http-session-20261223`) | sync and gc trees later (D1: not unified now) |
| WebSocket | `nogc_sync_mut/websocket` 1,231 (frames, handshake; real); `nogc_async_mut/websocket` 6 one-line mirrors + `upgrade.spl` 275; `http/ws` in three tiers 999/815/812; `io/ws_client_core.spl` 309; `browser_engine/net/{websocket_client,ws_handshake}.spl` (12 raw externs) | 7 + 6 lib | `nogc_sync_mut/websocket` (pure) + client over `net_service.client` | `http/ws` copies, browser sockets |
| SSH transport, channels | os `apps/sshd` 13,052 in 43 files (15 files, 8,053 lines, import kernel, crypto or externs); os `apps/ssh_client` 1,903 on main, 4,416 on L8 (imports 7 sshd modules: packet, transport, kex, cipher); os `tools/net/_SshTool` 1,044; lib: none (`src/app/io/ssh_sffi.spl` 384 wraps a host program) | sshd, SFTP client, terminal, explorer | sshd's packet/kex/cipher/transport/channel after L3's fixes | ssh_client's own transport and packet stream; `_SshTool` transport |
| FTP | `common/ftp` 1,493 (pure) + `nogc_async_mut/ftp` 1,390 (client; steps on L4's branch); `app/ftp` 271 | explorer, caret storage | these | `common/ftp/legacy.spl` 359 when its users are gone |
| TCP/IP/ARP/ICMP/UDP | os `services/netstack` 7,891 at L28: 18 pure files 4,230 (TCP table, ring, state machine, timers, ARP, Ethernet, IPv4/6, ICMP, UDP, socket table; only one os import, `os.kernel.errno.EMSGSIZE`, none of the service files; `tcp_state_machine.spl` imports `std.io_runtime`, which must go), service files 2,164, never-proven dccp/sctp/igmp/mld/dhcpv6 1,483; a small C stack (frozen); lib also holds pure pieces `bgp` 567, `dtls` 265, `ipsec` 331, `net/stun.spl` 434 (stay), and `nogc_sync_mut/tcp` 1,351/873 = a toy state model over tuples, no socket, no importer outside its folder in `src`, plus 103 lines of mirrors | SimpleOS only | L28's 18 files | lib toy `tcp` (1,454 + 145 test lines) |
| DHCP | os `tools/net/dhcp_client.spl` 197 (DHCPv4, a tool); dhcpv6 267 in netstack, unproven; lib: none | SimpleOS | message build/parse to `common/net/dhcp` when the stack gets its address that way | the tool's own wire code then |
| retry | `app/llm_caret/retry.spl` 201, `app/devhub/retry.spl` 89, `database/sql/retry.spl` 103, FTP "2 s without an answer" | each itself (caret retries on HTTP status, sql is not network) | nothing shared now: no move needs reconnects; a backoff type comes with its first user | none now |
| proxy | `nogc_async_mut/http_server/proxy.spl` 2,378, sync 401 (reverse proxy = server feature); `caret/.../proxy.spl` 111; os `proxy` 1,186 | - | no client proxy until a user asks; then one field of the connect target | none now |
| URL | `nogc_sync_mut/http/url.spl` 545 (10 lib importers), async and gc copies 261 each (byte-identical), `blink/url` 281, `browser_engine/net/entity/url_types.spl` 160, `validation/url_validator.spl` 288 | - | `nogc_sync_mut/http/url` | the two 261-line copies (shims) |

Mere mirrors today (good form, keep): `gc_sync_mut/{tcp,tls,websocket,http,http_client,http_server,net}` (3 lines a file),
`gc_async_mut/{tcp,tls,websocket}`, `nogc_async_mut/{tcp,tls,websocket}` except ech and upgrade.
Copies that pretend to be tiers: 28 byte-identical file groups, 7,038 lines (net 2,288: `__init__` 476 x3, telnet 634 x3;
mqtt 1,972; http 1,862; smtp 411; http_client 263; io 193).
Raw socket externs (pattern of section 4): lib+app 28 files, 174 declarations; simple-os 24 files, 84 declarations.
The same `rt_io_tcp_*` symbols are declared in both `sffi/tcp.spl` (25) and `io/driver.spl` (19): two files can disagree on one ABI.

## 2. The target

Three layers, no new directory tree, no new library unit.

**A. Pure protocol (no I/O, no `os.*`, no extern): unit `std-net`.**
- `std.common.net.ip.{ethernet, arp, ipv4, ipv6, icmp, icmpv6, udp}` and `std.common.net.tcp.{segment, state, table, ring,
  timers, cookies, socket_table}`: L28's files. Input: a frame or a call plus `now_ms`; output: frames to send and events.
- `std.common.ssh.{packet, kex, cipher, mac, transport, channel, auth_wire, sftp_wire}`: one transport for server and client.
- existing homes stay: `common/net/{addr, peer_address, host_name, http_core}`, `common/ftp`, `nogc_sync_mut/websocket`,
  `nogc_sync_mut/http/url`, DNS wire format (moves from the two dns folders to `common/net/dns_wire` when the twin dies).
- Crypto: the moved code imports `std.common.crypto` only. std has ed25519, x25519, sha256/512, hkdf, chacha20-poly1305,
  aes-gcm; it lacks an ML-KEM-768 body (its `x25519_mlkem768` folder holds contracts and receipts) and ECDSA P-384/P-521,
  and its P-256 files are thin (120 and 66 lines against 323 and 385 in os). What is missing moves from `os.crypto` with its vectors.

**B. Access: one owner, directory `src/lib/nogc_async_mut/net_service/`, unit `net-io`.**
- Server: `pump` (as landed). Client, new: `std.nogc_async_mut.net_service.client`, in the style of RemoteFs steps:

```simple
pub enum NetStep: Pending | Done | Failed
pub enum NetSecurity: Plain | Tls(server_name: text, trust_path: text, alpn: [text])
pub struct NetTarget: host: text, port: i64, security: NetSecurity, timeout_ms: i64
pub class NetClient:
    static fn new(driver: IoDriver, limits: NetClientLimits) -> NetClient       # shares a pump's driver when beside a server
    me begin_connect(target: NetTarget) -> Result<i64, NetError>   # one operation, one deadline: resolve, connect, TLS handshake
    me begin_read(conn: i64, max_bytes: i64, timeout_ms: i64) -> Result<i64, NetError>
    me begin_write(conn: i64, data: [u8], timeout_ms: i64) -> Result<i64, NetError>
    me begin_start_tls(conn: i64, security: NetSecurity) -> Result<i64, NetError>   # FTPS AUTH TLS, STARTTLS
    me step(handle: i64, budget_ms: i64) -> NetStep
    me cancel(handle: i64)
    fn result(handle: i64) -> Result<(), NetError>
    fn result_connect(handle: i64) -> Result<i64, NetError>        # the connection id
    fn result_read(handle: i64) -> Result<[u8], NetError>          # handed over once; empty + Done = peer closed
    fn result_write(handle: i64) -> Result<i64, NetError>
    fn peer_addr(conn: i64) -> text
    fn is_open(conn: i64) -> bool
    me close(conn: i64)                                            # never waits for the peer
pub fn net_wait(client: NetClient, handle: i64) -> Result<(), NetError>   # the ONE blocking loop
pub fn net_connect_wait(target: NetTarget) -> Result<NetConn, NetError>   # sync callers: NetConn.read/write/close
```
  `NetError`: kind (Refused, Unreachable, NameNotFound, Timeout, Tls, Closed, Cancelled, Limit, StaleHandle) + text.
  A stale handle: `step` says Failed, `result` StaleHandle (as RemoteFs). `NetClientLimits`: open connections, per host,
  bytes queued. The pump's `SvcAction.Connect` runs the same connect operation (one body, in `client.spl`); a server that
  dials out (FTP active mode) keeps using the action.
- Sync callers use `net_connect_wait` and `NetConn`: the same code, one loop, as `remote_fs_over` does. `TcpStream` stays the
  blocking primitive inside the owner and for the existing 75 importers; the gate refuses new importers.
- gc tiers: a file `gc_async_mut/net_service/client.spl` with one `export use` line, written when the first gc caller
  (browser_engine) moves. No second body anywhere (owner decision 2026-12-01: gc mirrors nogc async; imports name the tier).

**C. Backend seam (D1, unchanged): an extern set, no trait.** Linux: C runtime. SimpleOS: `kernel/net/tcp_shim.spl` defines
the same names in Simple over `std.common.net.tcp` and the drivers.
- TCP: `rt_io_tcp_{bind, accept_timeout, read, write_bytes, write_text, close, flush, shutdown, probe_peer, local_addr,
  peer_addr, set_nodelay, set_read_timeout}`, `rt_socket_set_{nonblocking, reuseaddr, reuseport}`, plus a connect that does
  not block (L1 chooses: `rt_driver_submit_connect`, which the C runtime has at `platform/async_driver.c:275`, or a
  start/finish pair; at most two new names). `rt_io_tcp_connect_timeout` leaves the seam afterwards.
- Readiness: `rt_event_loop_{create, register, deregister, poll, poll_get_fd, poll_get_ready, close}`. UDP: `rt_io_udp_*`.
- Names: `rt_dns_lookup` only as the Linux fallback for the system's own sources (hosts file, mDNS).
- TLS: `rt_tls_engine_*` (12 functions, `tls_engine/engine.spl`). Linux: OpenSSL C code. SimpleOS: `kernel/net/tls_shim.spl`
  defines them over tls13, which therefore gets a bytes-in/bytes-out face (its 43 socket externs in `context_io.spl` go).
- One declaring file per family: `sffi/tcp.spl`, `io/platform_event.spl`, `io/udp.spl`, `io/host_dns.spl`,
  `tls_engine/engine.spl`. `io/driver.spl` imports them instead of declaring its own (move 2).
- Unit rows to add in `unit_map.txt`: `nogc_async_mut/net_service` and `nogc_sync_mut/tls_engine` to net-io;
  `common/ssh` to net (`common/net` is there already). `io/http_client_core.spl` and `io/tls_stream_client.spl` sit in
  io-sffi, below net-io: they are not ported to the client, they die when their importers use `bounded_transport_v1` (unit http).

**TLS wrapping.** As approved for the pump: TLS is a wrapper around any session, no pump change. The same wrapper
(`net_service/tls_session.spl`: feed, take, read_plain, write_plain over `TlsEngine`) serves `NetClient` for `Tls(...)`
targets and `begin_start_tls`. FTPS's rule "discard plain bytes received after AUTH TLS" lives in the wrapper, once.

Not built: no `Transport` trait, no connection pool, no HTTP rebuild on the pump, no new unit. A second trait or pool is
added when a second user exists.

## 3. The moves, each one pull request that lands alone

Across repositories (D7): the lib pull request lands first and only adds; the os pull request then deletes its copy and
imports `std.*`; in between both build. simple-os takes the library as source: CI and `release.yml` check out
`ormastes/simple` `release/1.0.0` (floating, sparse `src/lib`) into `_simple_stdlib` and set `SIMPLE_LIB`; local runs use
`scripts/test/test_layout.shs --simple <repo> --rev <rev>`. `package.sdn` `donor_commit` (`e4b3a8f`, rc.74) has no reader.
What a move means for simple-os: (1) after its os pull request, simple-os no longer builds with a library older than the
lib pull request, so each such os pull request bumps `donor_commit` and names the lib sha, and `release.yml` must print the
lib sha it checked out into the release notes (today a release cannot be repeated). The other way round: simple-os
imports `browser_engine.net.{h1_client,fetch}`, `io.tcp` (10 files), the sync `http_server`, `http.h2` and
`websocket.handshake` from a floating library, so moves 6, 9 and 10 delete nothing before "no importer left on simple-os
main" is shown (simple-browser, a third repository, was not read). Each move also makes lines of both
`private_import_baseline.txt` files stale; they are deleted in the same pull request; (2) moved code runs in kernel images:
it must parse on the newest attested RC, hold the traps of facts.md (no `match` on non-integer constants, bytes widened
to i64 openly), and may not allocate per packet what the kernel never frees; (3) tests of moved code run on Linux in the
lib's CI, and simple-os keeps only the boot proofs.

| # | Move | Lane | Files | Lines | Risk | Proof |
|---|---|---|---|---|---|---|
| 1 | The gate of section 4, with today's lists as baseline | new small lane, both repositories | `check-private-import-baseline.shs` x2, two baseline files, one manifest row | +~250 | low | selftest fixtures; a branch that adds an extern or a file fails |
| 2 | Connect without blocking in IoDriver, then `net_service.client` (connect, read, write, cancel, deadline; resolve as a step; plain TCP first) | L1 | `io/driver.spl` (`_OP_CONNECT`, line 855), new `net_service/client.spl`, `client_types.spl`; `driver.spl` imports externs from `sffi/tcp.spl` | +~500, -19 declarations | medium (hot path of every server) | native: silent address, each `step` <= 5 ms, cancel returns the descriptor; 10,000 connects flat memory; pump exit test 25 of 25 unchanged |
| 3 | TCP/IP core to `std.common.net.{ip,tcp}` from simple-os main (corrected 2026-12-24: L28's TCP lands on simple-os main first, in the folder of the TCP it replaces, because the first boot of the network clients waits for it; the 18 pure files then move from that reviewed sha; row `doc/08_tracking/todo/netstack_pure_files_to_library_2026-12-24.md` in simple-os), with its host packet harness (36 RFC cases, loss runs, forged SYN runs) as lib specs; then os pull request: netstack imports std, `tcp_shim` unchanged | L28 | lib: 18 new files; os: -18 files, service files stay | os -4,230; lib +4,230, then -1,599 (toy `nogc_sync_mut/tcp`, mirrors, tests) | medium: move the reviewed sha; in the move commit only the import lines change | lib: the 36 cases and memory runs natively on Linux; os: boot with echo on the pump |
| 4 | TLS engine lands (`c92ee3e17c6` + seed twins), then `net_service/tls_session.spl` for pump and client; first users ssod and FTPS | L17, with L9 | engine as on the branch; +1 wrapper file | +~1,900 now | medium (security review done for the engine) | the 24 engine cases; openssl as peer both ways; 10,000 connections flat |
| 5 | FTP client on `net_service.client`: control and data connections, no own connect or timeout; RemoteFs unchanged | L4 | `ftp/client_channel.spl`, `client.spl` | -~150 | low | L4's 103 native cases twice; "cancel after every line" table; silent server: longest step 5 ms including the connect |
| 6 | Delete the lib's own TLS: `nogc_async_mut/io/tls*.spl` (5 files), `nogc_sync_mut/tls`, mirrors, `tls_stream_client`; callers (8 importers of `tls_sffi`) go to client + wrapper; then `rt_tls_client_*`/`rt_tls_server_*` | L17 | ~30 files | -~4,100 | medium: the async HTTP server's TLS path (`worker_owner`, `worker_wire`) moves to the wrapper in the same pull request; QUIC does not import these files (checked) | specs of the callers; grep shows no importer left; C runtime compile gate |
| 7 | SSH: pure files to `std.common.ssh`, after L3's security fixes landed in place; os sshd becomes a pump session over them, L8's client a `NetClient` user over the same transport | L3 (server, owner of the move), L8 (client) | about 20 of sshd's 43 files; L8 `connection/*` shrinks | os -~5,500 moved; ssh_client -~1,000 (own packet stream, kex glue) | high: crypto. Needs ed25519, x25519, sha256/512, chacha20-poly1305, aes-gcm, mlkem768 from `std.common.crypto`; same names exist there for most, none byte-identical with os | OpenSSH 9.6 both directions natively (L8's 12 login checks, L11's 33), then sshd in QEMU |
| 8 | TLS on SimpleOS: L31 restores the lost checks in os `tls13` now; then tls13 gets the engine face in `tls_shim`; its pure files move to `std.common.tls13` last | L31 | os `tls13`, `kernel/net/tls_shim.spl` | os -~5,000 at the end | high (crypto as in 7; 13 files, 4,670 lines touch sockets or the kernel today) | L31's red tests first; engine's 24 cases against the SimpleOS backend on the host; one boot |
| 9 | browser_engine/net and `ws_client_core` on `net_service.client`; http client transport likewise | L17 (http), browser session for its folder | `h1_client`, `websocket_client`, `ws_handshake`, `bounded_transport_v1` | -20 raw externs; lines not measured | medium | page-load specs; WebSocket echo natively |
| 10 | Byte-identical tier copies become one-line shims (net, http, http_client, url; mqtt, smtp in the same style) | L17 | 28 file groups | -7,038 | low | unit graph gate; specs of the kept side |

First are 1, 2, 3: they stop work that is done twice today (L4, L8 and L17 each work around the missing connect; L28
rewrites a TCP that would be written again for the library). 4 and 5 follow at once. 7 and 8 wait for the security fixes
in place; moving unreviewed crypto callers would hide the review diff.

## 4. The gate

Extend `scripts/check/check-private-import-baseline.shs`: it exists in both repositories (two different files with one
contract: `file|name` lines, a list that may only shrink, a stale line fails, exit 2 when nothing was checked) and is enforced (ormastes/simple: blocking push row `push-private-import-baseline`; simple-os: CI step). A new
script would run unscanned on its own pull request, and simple-os CI has no `scripts/` of the library (sparse checkout).
New mode `--net-access` with baseline `net_access_baseline.txt` (lines `path|rule|name`); committed-content mode as the
other gates; a baselined line that is gone is stale and fails; `--selftest` with a fixture per rule.

- **R1, extern declarations.** `^\s*(pub )?extern fn rt_(io_tcp_|io_udp_|tcp_|udp_|socket_|dns_|tls_client_|tls_server_|
  tls_engine_|event_loop_|driver_submit_|http_request|http_download|unix_socket_)`; simple-os: `tls_` for the three `tls_*_`
  and also `net_|sock_`.
  Owners in lib: `nogc_sync_mut/sffi/tcp.spl`, `nogc_async_mut/io/platform_event.spl` (and `driver.spl` until move 2), `nogc_sync_mut/io/{udp,
  host_dns,tls_sffi}.spl`, `nogc_async_mut/io/udp.spl`, `nogc_sync_mut/tls_engine/engine.spl`. Owners in simple-os:
  `kernel/net/*`, `services/netstack/netstack_init.spl`, drivers. Starting list: lib 21 files outside the owners
  (browser_engine 3, redis 2, quic 2, `http_server/embedded`, `io/http_client_core`, `io/tls_stream_client`, `sffi/host`,
  `sffi/net`, `service/extern`, `udp_server`, `nvfs_posix/socket_nonblock`, `host_power`, `font_provider`, `qmp_client`,
  and in apps `docker_unix_byte_transport`, `spm_transport_host`, `llm_caret/server`) of 28 files with 174 declarations;
  simple-os 20 files outside the owners of 24 with 84 declarations (`examples/simple_os` 7, `arch/x86_64` 3, `kernel/boot` 3,
  `tools/net` 2, `tls13` 2, sshd, dbd, jtag).
- **R2, importers of the low level.** `use` of `io.tcp`, `sffi.tcp`, `io.driver`, `io.udp`, `io.tls_sffi`, `io.host_dns`,
  `io.http_sffi`, `io.tcp_backend`, `host_io.net`, `tls_engine` (also under the short names `std.io.tcp`, `std.net.tcp`) from
  outside `nogc_async_mut/net_service/` and `nogc_async_mut/io/`. Starting list = today's importers (io.tcp 75 files,
  http_client_core 28, io.driver 14, tls_sffi 8). simple-os: `os.userlib.net`, `os.kernel.net`, `os.services.netstack`,
  `os.tls13`, `os.tls12` from outside those folders: 44 files today. This is what refuses new connect, resolve
  and handshake code: it cannot be written without one of these imports.
- **R3, no new file in a dying place.** Lib: `nogc_sync_mut/tcp`, `*/tls` (not `tls_engine`), `nogc_async_mut/io/tls*`,
  `browser_engine/net`, `net_server`. simple-os: `services/netstack` (protocol files), `tls13`, `tls12`, `apps/sshd`,
  `apps/ssh_client`, `http`, `http2`, `http3`, `proxy`, `tools/net`. Baseline = main's file lists plus the files of the
  running branches at the day the gate lands (L28 `47428990`: 3 new netstack files; L8 `9667942a`: ssh_client 9 -> 17
  files; L3 and L31 heads), so no running lane is blocked; nothing beyond them. A new protocol file
  is born in the library. Frozen `src/os` and `examples/` in ormastes/simple: any change to their lists fails.
- Rows: ormastes/simple `local-net-access-owner` (required `fast-gates` job and `land.shs`); simple-os a second CI step.

### 4a. As built (L36, 2026-12-23)

Deviations from section 4, accepted by the coordinator:

- Not judged: `src/compiler` (binds externs for programs; merged #19544 and #19535 would have been refused),
  `examples/simple_os/arch/*/*_probe_entry.spl` (boot proofs; #81, #84) and `os.kernel.net.thread_shim` (threads, not
  network; #96, #84). `src/os` and the frozen `examples` tree are left to `check-frozen-migrated-sources.shs`.
- R2 also covers `io.http_client_core`, `net.udp` and `sffi.net`; simple-os judges the library's low-level modules too.
  R3 covers `tcp/` in every tier.
- With `--base` only what the range changes counts: a finding the merge-base had never fails, a line fails as stale only
  when this range removed its finding, older stale lines are reported. Without `--base` the whole tree is judged; no CI
  job does that in ormastes/simple yet, simple-os does it weekly.
- Files of running lanes are lines `announced <date> <lane>|path|rule|name`: never stale, and no more can be added.
- The required row runs a short check of the patterns; the 28 fixtures run under `--net-access --selftest`.

Files in the lists on the day it was built (a file counts once per rule):

| | R1 | R2 | R3 | Lines | Announced |
|---|---|---|---|---|---|
| ormastes/simple | 21 | 149 | 107 | 360 | 2 |
| simple-os | 19 (20 above, less one probe entry) | 46 (44 above, for the `os.*` modules only) | 138 | 240 | 22 |

What the gate cannot see:

- Use through wrappers: `sffi.host` (33 importers), the tier `tcp.*` modules (33), `service.extern` (7),
  `io.tls_stream_client` (5).
- Externs outside the prefixes of R1: `rt_http_get/post/...`, `rt_win_https_*`, `rt_io_socket_*`, `native_udp_*`, `socket`.
- Imports in a group (`io.{tcp}`; none exists today), and new R1 or R2 code inside the owner folders.
- It cannot tell a move from a copy: renaming or splitting a listed file is refused.

## 5. What does not move

- Drivers (virtio-net and others), `kernel/net/*_shim.spl`, `rt_net_socket_facade.spl`: they ARE the SimpleOS backend.
- `_NetstackService/*`, `netstack_init.spl`, `net_dma.spl`, `net_capabilities.spl` (2,164 lines): IPC, DMA, process and
  syscall handling, the service around the library.
- The C stack in the kernel: frozen, dies with the launch mode that uses it; nobody ports it.
- dccp, sctp, igmp, mld, dhcpv6 (1,483 lines): never proven with traffic, no user. They stay untouched; R3 stops growth.
- sshd's pty, shell, exec, host-key loading and account lookup; secrets storage; the server process and its recipes.
- `os.crypto` as a whole (45,179 lines): only the primitives SSH and TLS need are settled, one by one, in moves 7 and 8.
- QUIC and HTTP/3 (`io/quic` 5,654, `quic` 1,202, `http/h3` 1,765): own handshake by design, no lane, no SimpleOS user.
- The sync and gc HTTP server trees and the two diverged `http` trees: D1 said "not unified now"; R2 and R3 freeze them.
- mqtt, smtp, imap, redis, telnet: same disease (mqtt is three identical copies); only move 10's shims, no redesign.
- `windows_tcp.spl` (421) and `sosix/network.spl`: backends of the seam, not callers.
- Unix-socket IPC (`docker_unix_byte_transport`, `local_unix_rpc_v1`, spm transport): local, not network; they stay on the
  baseline of R1 until someone needs them on the pump.
- The frozen `src/os` copy in ormastes/simple: not edited, not moved; deleting it is the owner's call.

## 6. Not verified

- Importer counts come from one pattern pass over `src` (tests left out); line savings are file sizes, not diffs.
- `nogc_sync_mut/tls` and the two `http` trees were sized and diffed, not read; "right one" for HTTP is by use count.
- Whether std's crypto primitives pass the vectors os's pass, and whether mlkem768 and x25519 exist in usable form.
- The unit of `net_service` (no row found in the generated manifests at `d4ab010c2f5`). `pump.spl` imports
  `nogc_async_mut/service/event_reclaim` (unit orchestration, which today depends on io-sffi, not on net-io): if the graph
  gate objects, `event_reclaim` is re-homed, the pump does not move. L1 runs `check-lib-unit-graph.shs` first.
- The toy `nogc_sync_mut/tcp` has four test files as its only users outside its folder; their content was not read.
- The two gate scripts were read at their headers only; whether `messaging` (redis) may depend on net-io was not checked.
- L3's and L31's branches were not read; SSH file split (about 20 of 43) is by import lines on main.
- The certificate verifiers were not compared for correctness. simple-os main moved during reading (live `922a569d`).
