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
auth:
  accounts: "/etc/simple/accounts.sdn"
audit:
  path: "/var/log/ftpd-audit.log"
tls:
  allow_cleartext: false
```

- Outside Linux the server refuses to start: it cannot tell there whether it runs as
  root, and it has no confined file access to serve files with.
- The server refuses to run as root. Start it as another user; for port 21 give
  the program the capability `cap_net_bind_service`, or redirect the port.
- Accounts are read at the start only: after a change restart the server. A
  password needs 12 characters or more and must not contain the account name.
- The connection is not encrypted, so plain FTP is not for open networks: who can
  read or change the traffic has the password and the files. Addresses other than loopback need
  `tls.allow_cleartext: true`; `AUTH TLS` is refused until TLS is built.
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
- Not meant for many users yet: a login holds the whole server for about 0.4 s
  while the password is checked, transfers of other clients included. Checks use
  at most half of the time, and a login waits 20 s at most. When a check
  takes 0.37 s, about 27 logins started in the same moment fit into that time; the
  others get 421 and have to come back. On an overloaded host a check takes
  longer, and so does the login of everybody. The wait after a check goes by the
  clock, so a check that has to wait for a processor is paid twice: by its own
  login and by the next one. One run on an overloaded host had good logins of 13
  to 27 s; their cause was not measured, and they did not come back in 60 logins
  (slowest 3.2 s, at most 0.41 s without these waits). This ends with the password
  pool: worker processes for the checks are the next step, and replace that wait.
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
  `SIZE` or `MLST` and compare it with the local file.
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
