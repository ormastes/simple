# FTP server (`src/app/ftpd`)

```
ftpd account --name bob --home /srv/ftp/bob --password-file pw > accounts.sdn
ftpd check --config ftpd.sdn
ftpd serve --config ftpd.sdn --stop-file /run/ftpd.stop
```

```
listen: ["127.0.0.1:2121"]
state_dir: "/var/lib/ftpd"
passive_ports: "50000-50100"
active_mode: false
stall_timeout_ms: 60000
max_upload_bytes: 0
min_free_bytes: 104857600
password_workers: 0
password_memory_mib: 512
password_waiting_per_worker: 4
password_deadline_ms: 5000
auth:
  accounts: "/etc/simple/accounts.sdn"
audit:
  path: "/var/log/ftpd-audit.log"
tls:
  allow_cleartext: false
  required: false
  cert_path: ""
  key_path: ""
```

- Outside Linux the server refuses to start: it cannot tell there whether it runs as
  root, and it has no confined file access to serve files with.
- The server refuses to run as root. Start it as another user; for port 21 give
  the program the capability `cap_net_bind_service`, or redirect the port.
- Accounts are read at the start only: after a change restart the server. A
  password needs 12 characters or more and must not contain the account name.
- Explicit FTPS is supported on the server via `AUTH TLS` -> `PBSZ 0` -> `PROT P`:
  - Configure `tls.cert_path` and `tls.key_path` (both required together) to
    advertise `AUTH TLS`, `PBSZ`, and `PROT` in `FEAT` and enable negotiation
    (`AUTH TLS` -> `234 Proceed with negotiation`, `PBSZ 0` -> `200 PBSZ=0`).
  - Set `tls.required: true` (requires both `tls.cert_path` and `tls.key_path`)
    to allow non-loopback binds without `tls.allow_cleartext` and enforce TLS:
    cleartext `USER`, `PASS`, and `PROT C` are refused with `534`, and
    unprotected data connections are refused with `522`.
  - Without `tls.required: true` and without `tls.allow_cleartext: true`, the
    server listens on loopback addresses only. Plain FTP does not encrypt
    passwords or files; client-side explicit FTPS in `src/app/ftp` is planned
    next.
- The accounts file must have mode 0600. `state_dir` and the audit file must be
  writable, else every login is refused.
- Only accounts with the role `ftp` may log in (`ftpd account` sets it). Without
  it the client sees "Login incorrect"; the audit log has the reason.
- A transfer in which no byte moves for `stall_timeout_ms` ends with 426.
  The idle timeout of the service (`limits.idle_timeout_ms`) counts for control
  connections only.
- An upload that makes a file larger than `max_upload_bytes` (0: any size) ends
  with 552, one that would leave less than `min_free_bytes` on the disk with 452.
  The default for `min_free_bytes` is 100 MiB. A disk image smaller than that, as
  on SimpleOS, refuses every upload until the key is set lower.
- A connection to the passive port from another address is closed; the port stays
  open for the client for up to 30 s. Somebody who shares the client's address
  (behind the same NAT, or on the same computer) can take that connection first.
- Not released for SimpleOS disks yet: replacing a file by a rename needs the
  atomic replace of the FAT32 library.
- `limits.max_send_queue_bytes` is 131072 when it is not set, and less is refused:
  a piece of a file or listing (at most 64 KiB) and the replies to a burst of
  commands. Every connection has one, so the value costs memory per connection.
  The start log names the limits in effect.
- Failed logins slow an address and a name down, and lock an address after ten:
  a login that is locked or has to wait more than 5 s gets 421 without a check. The client reads "Too many
  logins" as on a full server; the audit log has `too many failed logins` for the
  first and `too many logins` for the second.
  `state_dir/ftpd-throttle` keeps that over a restart, under the key in
  `ftpd-throttle.key` (both 0600). When the key is lost or the table damaged, the
  audit log says so, the old table is kept as `ftpd-throttle.damaged`, and for ten
  minutes all addresses that are not in the table share one login check a second.
- SIGTERM, SIGINT and the stop file stop the server in order: clients without a transfer get 421; a running
  transfer has 30 s to finish, so the stop takes at most 30 s. A second signal does nothing.
- The server refuses to start when the stop file is already there. Keep it in a folder
  that only its owner can write: who can make the file can stop the server. The check
  follows links, so the folder must belong to the owner of the server. The server does
  not remove the file: who made it does, in the unit of a supervisor before the start.
  Until then every start is refused with 3.
- `state_dir` and the folder of the audit log must not be links: every start with one is
  refused, because a new file in it could not be synced.
- After a crash at the first start a folder `.secret-...` may stay in `state_dir` or
  beside the audit log. Only its owner can read it, and it can be deleted.
- Exit codes: 0 stopped in order, 1 failed (a supervisor may start it again), 2 wrong
  command line, 3 configuration, accounts, stop file or root refused.
- Password checks run off the event-loop thread in jailed `PasswordPool` worker
  processes (`password_workers`: `0` = auto `processors - 1`, capped by
  `password_memory_mib / 96`; defaults `0`, `512` MiB min `96`,
  `password_waiting_per_worker: 4` min `1`, `password_deadline_ms: 5000` min `1000`).
  Each worker handles one Argon2id check at a time without stalling transfers or
  other clients; one check runs at a time per client address and per account name.
  When workers spawn, `PR_SET_DUMPABLE=0` is enabled so `/proc/<pid>/fd` is hidden
  from non-root inspection.
- If a password worker dies or times out (`WorkerEnded`), the attempt counts
  against the client address only (`record_cancelled`), never the account. If a
  stored verifier cannot be parsed (`Damaged`), the client receives the same
  `530 Login incorrect` and throttle penalty as a wrong password while the audit
  log records `outcome=error reason=damaged password verifier` (no verifier or
  password bytes).
- `PASS` lines are parsed directly from raw bytes (`handle_pass_line`) without
  allocating an immutable `text` copy of the password, and temporary secret byte
  buffers are volatile-wiped in place (`secure_zero_u8_slots` / `fill_span`).
- `ftpd` reports its per-session retained memory bound (`sessions_hold(32768)`)
  to `ServicePump` so the connection memory budget includes `FtpConn`,
  `FtpChannel`, and `LinuxFiles` state.
- Accounts are confined to their home. Symbolic links inside it are refused.
- A file replaced by an upload keeps its mode, not its owner or group: both become
  those of the server, so 0640 then opens it to the server's group. A new file gets
  0644 less the umask.
- A new upload (`STOR`) appears under its name only when it is complete; until
  then an existing file stays as it was. FTP marks the end of an upload only by
  closing the connection, which also happens when a client is killed. Before it
  replaces a file, the server therefore waits 0.1 s and gives up if the client is
  gone. A new name is published without the wait, after one look at the control
  connection. A gap remains: the client's second close can arrive later than that
  (after packet loss), and FTP without TLS has no proof of the end of a file.
  The way out is on the client's side: after an upload ask for the size with
  `SIZE` or `MLST` and compare it with the local file. Over an explicit FTPS
  data connection (`PROT P`), `STOR` confirms completion via TLS `close_notify`
  (`TlsRead.CleanEnd`), closing the plain-FTP truncation ambiguity.
- `ABOR`, a reset or a lost data connection never publish an upload. `RNFR` and
  `RNTO` onto an existing file replace it in one step on Linux.
- A resumed upload (`REST` then `STOR`) and `APPE` change the file in place: when
  they are interrupted, the part that arrived stays under the real name, and the
  client can ask for its size with `SIZE` and go on.
- File transfers need `TYPE I`. `NLST` and `LIST` take a directory, no patterns.
- IPv6 addresses in `listen` are refused: the native runtime has no IPv6 yet.
- When the entry of a login, a transfer or a change cannot be stored, that request
  is refused (421 or 451) and the server keeps running. It exits with an error when
  an entry of the connection service itself is lost (a connection refused by a
  limit, a login that succeeded) or memory is no longer reclaimed: run it under a
  supervisor that restarts it.
- When the memory budget for connections is used up, the server goes on with the
  places it has made and makes no more until memory falls, in practice until it is
  restarted. It says so in one line: "memory for connections is used up".
