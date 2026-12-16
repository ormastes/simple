# Windows atomic-write temp path may exceed MAX_PATH, failing hirkey publication (P2, open)

## Observed facts (Windows, 2026-12-16)
- Full debug-CLI `native-build`, cache dir `.../phased-selfhost/p5-debug-20261216/cli-debug/cache`, failed with
  `[hir-shard] failed shard=2/4 claimed=22 reason=HIR shard hirkey record publication failed`.
- The first worker failure blocked the ledger; every other worker then failed with `ledger-blocked`.
  Result: `failed_modules=1693`.
- Restarting with the same cache on a short `subst R:` drive got past the point where it failed.
  The build was not shown to complete.
- The ledger dir `C:/dev/lanes/rel100-bootstrap-closure-20261209/build/bootstrap-closure/5ffd7e98abf-20261209T142115Z/phased-selfhost/p5-debug-20261216/cli-debug/cache/hir/mir-queue-19332-0`
  is 171 characters (counted with `${#p}` in sh).

## Code (verified against release/1.0.0 a84d6ed9135)
- `native_file_worker_hirkey_publish_v1`: `src/compiler/80.driver/driver_build/native_file_worker_v1.spl:887`.
- Target `{queue}/{sha256_text(path)}.owner-hirkey`: same file, `:885`. The `.deps` record is published just
  before it (`:946-949`), and that publish succeeded.
- Written through `file_atomic_write`: `src/lib/nogc_sync_mut/io/file_ops.spl:417`. That goes through
  `file_atomic_write_encoded_text` (`file_ops.spl:312`); the hop from there to the C writer is not traced.
- The C writer in `src/runtime/runtime_native.c` builds `<path>.tmp.<pid>.<seq>` and opens it with `rt_crt_open`
  (`:21792-21796`, Windows branch). `seq` is a per-process counter (`:21722`).
- `rt_crt_open` is a narrow `_sopen_s` (`src/runtime/runtime_crt_file.h:13-26`): no wide path and no `\\?\`
  prefix. The rename at `:21876` is long-path capable, so the temp open is the only step that is not.
  No `longPathAware` manifest exists in `src`.

## Inference
- Not verified: that `{queue}` at `:885` is this ledger dir. If it is, the hirkey target is
  171 + `/` + 64 hex + `.owner-hirkey` = 249 characters. The temp path then adds `.tmp.` + a 5-digit pid + `.` +
  seq, which is 260 + seq digits, over the 259 usable characters.
- The matching `.deps` target is 241 characters, so its temp path is 252 + seq digits and stays under. That
  is consistent with the `.deps` publish succeeding.
- Why the failure came at `claimed=22` rather than on the first hirkey publish is not explained.

## Confirmation step
- Rerun with `SIMPLE_FILE_ATOMIC_WRITE_TRACE` (`runtime_native.c:21703`). It should report stage `temp-open`
  (`:21810`).

## Related
- `windows_native_incremental_cache_persist_path_too_long_2026-09-24` (fixed, Rust seed): the same class of
  problem on a different path.

## Possible fixes
- Use a `\\?\` wide path for long temp paths.
- Shorten the temp suffix.
- Shorten queue file names to a 16-hex sha prefix.
