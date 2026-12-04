# HIR shard cache publication fails with an I/O refusal, cold or warm (2026-12-04)

**Status:** open. Root cause not identified. The failing operation cannot be named
from the evidence, because the cause is dropped before it reaches any log (see
"Why the operation cannot be named").

**Renamed.** This was requested as
`hir_shard_cache_publication_io_refusal_stale_state_2026-12-04.md`. The
stale-state hypothesis is **disproved** below, so the name leaves that out.

## Symptom

Phase 4 (`p4-cli-debug-xray`, source `fb57212a678` for run2, run3 and wa4; run1 was
`d8a7dd2ff7a`, snapshot `d7e453...` vs `01f0f5...`, which likely explains run2 `cached=0`, P3b sha256 `d958a42545c31c48`)
stops in the HIR shard pre-pass with this error:

```
[ERROR]   HIR shard cache publication failed for <snapshot>/src/...
[ERROR] phase 3 FAILED (go-to-end: failure not attributable to modules)
```

The error is raised at `src/compiler/80.driver/driver_hir_pipeline_lowering.spl:1014-1015`:
`hir_cache_store_encoded_in_owned_scope` returned false, and
`hir_cache_last_refusal_is_io_v1()` (`driver_hir_cache.spl:1265-1267`) found
`_hir_cache_last_reason == "io-write"`. The pool then cancels every other
worker (BLOCKED), the link is blocked, and the build cannot produce a binary.

| run | cache state | failing module | progress line just before the error |
|---|---|---|---|
| run2 (wa2) | warm (run1 dir) | `src/lib/nogc_sync_mut/io/sysinfo_ops.spl` | `done=122 succeeded=122 cached=0` |
| run3 (wa3) | warm (run1+2 dir) | `src/compiler/10.frontend/core/source_facts.spl` | `done=323 succeeded=223 cached=100` |
| **wa4** | **cold** (`build-p4-0353` moved aside) | `src/compiler/00.common/assurance/representation_context_v1.spl` | `done=206 succeeded=206 cached=0` (wa4 log line 9471-9472) |

## Stale state from an aborted run is NOT the cause

1. **The cold run wa4 fails the same way.** The directory was moved aside to
   `build-p4-0353.stale-run1-3` before launch, and the progress line before the
   error shows `cached=0`. wa4 then lowered serially in the main build, and
   line 20180 reads `HIR shard pool recorded 1705 failed module(s) ... link
   blocked`. So wa4 is **not** past the failure point and cannot produce a binary.
2. **The same `io-write` refusal occurs in every run, including outside the
   shard path.** There it is only counted:
   - run1: `[hir-cache] store failed at write: .../dc1ff8937ce7...parser-v4.hir`, summary `io_failed=1 reason=io-write`.
   - wa4 main build: `store failed at write: .../ff6a074ea9b6...parser-v4.hir`, summary `stores=1767 io_failed=6 reason=io-write` (about 0.3% of stores).
   Only the shard path (`driver_hir_pipeline_lowering.spl:1014`) treats it as fatal.
3. **The same module at the same snapshot failed in run2 and stored in run3.**
   (Equal keys were not proven.) In run3 the `sysinfo_ops` entry `ef81bff7...parser-v4.hir` (40282 bytes, mtime
   `09:51:11`, inside the run3 window) published cleanly into the same stale
   directory.
4. **The stale directory holds nothing that could refuse a write.** Checked
   with `/usr/bin/find ! -perm -u+w` (0 hits) and `iconv` over every entry (0 invalid).
   `build-p4-0353.stale-run1-3/.../cli-debug/cache/hir` contains 2909
   `*.parser-v4.hir` entries, `.by-source/` (idx plus 0644 `.idx.lock`), `.used/`
   and one `mir-queue-*`. It has no `*.tmp.*`, no non-regular files and no
   unwritable entries. Every stored entry is valid UTF-8. `checksum` rejects are 0
   in every summary.
5. **No reaper or sweep removes in-flight temps.** The C writer stages
   `<final>.tmp.<pid>.<seq>` (`runtime_native.c` `spl_file_atomic_write_data`).
   `_dcb_maybe_reap_orphan_file` (`disk_cache_bound_v1.spl:74-93`) and
   `_disk_bound_maybe_reap_orphan_file` (`disk_bound.spl`) delete a temp only
   when it is older than `DISK_BOUND_STALE_TMP_AGE_SECS = 3600`. Both sides use
   seconds: `rt_time_now_seconds` is `time(NULL)` and `rt_file_stat` returns
   `st_mtime`. `disk_cache_sweep_v1` deletes only flat entry names, which never
   include `*.tmp.*`. A refusal from storage admission is classed
   `over-storage-cap`, not `io-write`.

## Why the operation cannot be named

Line numbers are as of `fb57212a678` (`disk_bound.spl` differs on release/1.0.0).
Census by `/usr/bin/grep -rn` over `src/`.

`io-write` is set at exactly one place, `driver_hir_cache.spl:1120-1122`, when
`file_atomic_write(final_path, content_text)` returns false. That bool collapses
two separate failure families:

- **Codec, before any syscall:** `file_atomic_write` (`file_ops.spl:260-263`)
  maps every `Err` from `file_atomic_write_encoded_text` to false. That
  includes `external_encode_internal` / `external_validate_utf8`,
  `io_external_text` and `to_internal_text`
  (`file_external_compat.spl:38-50`).
- **C writer:** `rt_file_atomic_write_impl` returns 0 on a null content
  handle (`rt_core_as_string_or_data`). `spl_file_atomic_write_data` returns 0
  on a null path, a failed parent create or a failed malloc. It also returns 0
  when `open(O_EXCL)`, `fwrite`, `fflush`, `fchmod`, `fsync`, `fclose` or
  `rename` fails. No errno is kept.

The shard worker's stderr is not transported (`first-error ... exited 1
without publishing a cause`). As a result, not even the
`[hir-cache] store failed at write: <path>` line from the worker reaches the log.

A secondary defect (it adds to the confusion but does not cause it):
`_hir_cache_last_reason` is never reset per store. The
`hir_cache_parser_record_valid_v1` early return in
`_hir_cache_store_receipt_in_owned_scope` returns false without setting a
reason, so a later refusal can be misattributed to an earlier `io-write`.

## Unrelated failure seen in the same logs

run2's final error is a separate failure: `MIR shard aggregate failure (memory
budget cannot fit an explicitly requested MIR worker alongside the
coordinator)`, with worker estimate 40064585 kB against a tree budget of 25165824 kB.

## Options (owner / coordinator decision)

1. **Preserve the cause (diagnostic).** Make `file_atomic_write` report its
   failure class (codec reason vs. C step plus errno) into
   `_hir_cache_last_reason`, and publish it through the shard ledger
   `first-error`. This edits compiler-dependency source (`80.driver`,
   `std.nogc_sync_mut.io`), so it **rekeys the build**.
2. **Change the classification.** A single `io-write` in a shard worker is a
   slow build, not a wrong one: retry the publish once, then fall back to
   UNCACHED (status 3), as the codec branch already does. This also **rekeys
   the build**.
3. **No-source rerun.** Run with `SIMPLE_HIR_SHARDING=0`, optionally under
   `strace -f -e trace=openat,rename,fsync,fchmod -o ...`, to get the real
   errno or codec reason. As a `SIMPLE_*` key this probably moves the cache scope.

## Evidence locations

- `/home/yoon/dev/p4clean-lane-20261201/run{1,2,3}-p4-0353/p4-cli-debug-xray.log`
- `/home/yoon/dev/p4clean-lane-20261201/build-p4-0353/logs/p4-cli-debug-xray.log` (wa4, cold)
- `/home/yoon/dev/p4clean-lane-20261201/build-p4-0353.stale-run1-3/p4-from-p3b/cli-debug/cache/hir`
- `LANE_NOTES.txt` entries takeover4-6
