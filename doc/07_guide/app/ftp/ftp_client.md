# FTP client

`ftp --help` (`src/app/ftp/main.spl`) lists the commands and options. The library
is `std.nogc_async_mut.ftp`; its interfaces and limits are in section 4.5 of
`doc/03_plan/os/services/simpleos_advanced_services_plan_2026-12-22.md`.

- Memory: a listing stops with an error above 65,536 entries or 8 MiB. An entry
  costs about 620 bytes, so the longest listing of short names takes about 41 MB
  (rc.78 frees no temporaries). Transfers need about 2 MB for any file size.
- Uploads never damage a file that was there (`client_upload.spl`, `FtpUpload`,
  one way for `put` and `FtpRemoteFs`). A file is replaced by storing under
  `ft<random>.tmp` in the same folder, comparing the size, then renaming. It gets
  the owner and mode of a new file, and a link is replaced, not followed. A
  server that refuses to rename onto a file can no longer be used to replace
  one; the client reports it: `rm` the old file first, then `put`. A new name is stored directly only when the server says that
  there is no such file. Appended bytes stay after a failure; the message tells
  the size.
- A lost connection or a killed client can leave the `.tmp` file behind, or a
  part under a new name; after a lost connection the message names it. Without SIZE and MLST a shortened upload is not noticed.
- A cancel sends ABOR and closes the data connection two seconds later at the
  latest. The TCP layer has no reset, so a server that ignores ABOR stores the
  part; the client then deletes it.
- In steps, for a window that must not stop: `FtpRemoteFs.connecting(addr,
  timeout_ms)`, `begin_connect(user, password)`, then the functions of
  `steps()` (`remote_steps.spl`). `begin_<operation>` gives a handle,
  `step(handle, budget_ms)` works for about that long and never waits for the
  server, `cancel(handle)` starts the clean-up, which further steps finish.
  One operation at a time. Each one ends by itself after `operation_ms` (ten
  timeouts; more for a chunk or for the end of an upload), then as if it was cancelled. The clean-up has 5
  seconds; after that the connection is closed.
- A cancelled operation is never Done and sends nothing more, except to clean
  up. `last_error()` tells what the server had done already ("too late") or may
  have done ("unknown whether it happened", "may remain").
- A connection is usable only after the whole login. A login that fails or is
  cancelled closes it; `begin_connect` (or a new `FtpClient.connect`) starts
  again. Connection and login together have three timeouts.
- `result_read_range` gives an empty array only for the confirmed end of the
  file. Handles of another or an earlier connection are never valid.
- No error shows the server's words between the password and the end of the
  login: some servers repeat the command.
- A cancelled or failed replacement leaves the old file; after a cancel in any
  part of an upload its transfer id is no longer valid.
- Two things still wait in a step: the lookup of a host name, and connecting
  (at most 20 ms, then twice as long each time up to the timeout, for the
  control and each data connection). A server that answers a connect at once
  costs nothing; a host that never answers holds one step for half the timeout.
- The functions that wait (`FtpClient`, `FtpUpload`, `remote()`) are loops over
  the same steps.
- Tests: `test/03_system/ftp_client/unit/ftp_steps_spec.spl` for the steps,
  `test/03_system/ftp_client/ftp_client_steps.shs <ftp> <conformance> [<ftpd>]`;
  the memory checks hold for native binaries only.
