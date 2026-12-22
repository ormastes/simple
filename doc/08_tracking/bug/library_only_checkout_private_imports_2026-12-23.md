# A library-only checkout rejects private imports the repository only warns about

**Status:** open. **Severity:** P2. **Lane:** interpreter and JIT runs with the
Rust seed; native builds are not affected.

The module loader turns a private import into a warning when it is listed in
`scripts/check/private_import_baseline.txt`, found from the module's own
repository root. A checkout that holds only `src` (another repository's CI, an
extracted archive) has no such file, so the same import is an error.

`external_file.spl` is fixed. Still importing private names:

- `PureDatabase`, `postgres_mimic` (JIT only): `file_canonicalize`
  (`sffi/fs.spl`), `text_from_codepoints` (`utf8.spl`).
- Async `http_server`: `default_server_config`, `channel_new`,
  `net_backend_summary`, `thread_spawn_with_i64_args_id`,
  `thread_join_by_id`, `tcp_backend_{bind, bind_with_reuseport, local_addr,
  close, set_nonblocking, set_nodelay}`.

**Fix:** make each `pub`, remove its baseline line, and add a check that runs
from an extracted `src` tree.
