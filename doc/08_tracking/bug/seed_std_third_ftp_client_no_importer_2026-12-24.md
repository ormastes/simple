# The seed's std tree holds a third FTP client that nothing imports

Status: OPEN. Found by the duplicate search of 2026-12-24, by reading.

`src/compiler_rust/lib/std/src/host/common/net/ftp.spl` (621 lines, "FTP Client
- Async FTP client") is exported by `host/common/net/__init__.spl:9`
(`export ftp.*`). No file in `src`, `test`, `scripts` or `config` imports it,
and its own imports do not resolve: `scripts/check/use_target_resolves_baseline.txt`
carries `units.net`, `units.url`, `units.file`, `units.size`, `units.time` as
MODULE_MISSING and `io.fs IoError` as MEMBER_MISSING for it.

The one FTP implementation is `std.common.ftp` with `std.nogc_async_mut.ftp`.
Wanted: delete the file and its export line, with the six baseline rows. Not
done with the facade clean-up because the seed's std tree has its own owners
and a seed build was not part of that change.
