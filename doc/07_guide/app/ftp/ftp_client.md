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
- Tests: `test/03_system/ftp_client/ftp_client_steps.shs <ftp> <conformance> [<ftpd>]`;
  the memory checks hold for native binaries only.
