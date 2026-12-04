# HIR shard cache publication fails with an I/O refusal, cold or warm (2026-12-04)

**Status:** fix in review (`work/hir-cache-publish-fix-20261204`): the fatal
classification is removed and the refusing half is now reported. The failing
syscall/errno is still unknown. `strace -f` cannot run the sharded build (see
the probe below). An in-process route is still untried.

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
- `LANE_NOTES.txt` `[takeover7-probe]` entries; `probe.full.strace.gz` (exit-127 evidence)

## Errno probe (2026-12-04, takeover7): strace cannot observe this build

The plan was a P4 rerun under
`strace -f --seccomp-bpf -Z -e trace=openat,write,...,rename*,mmap,brk`, run in
a new build root, to catch the failing syscall. Four attempts were made and
none reached the HIR pass:

1. `SIMPLE_TIMEOUT_SECONDS=0` in the environment: the HIR pool refused to start
   (`unsupported HIR worker environment key: SIMPLE_TIMEOUT_SECONDS`,
   `worker_hir_profile_v1.spl:343`). The base run script never sets it.
2. Attempts 2-4 (with or without `--seccomp-bpf`, with any filter): both HIR
   workers exit 127 before claiming a module, giving `frozen retirement
   receipt invalid (... exit=127)`. An unfiltered trace shows the cause. The
   worker child runs `setpgid; dup3 x3; fchdir; ptrace(PTRACE_TRACEME) = -1
   EPERM`, writes `1` to its status pipe and calls `exit_group(127)`. The
   coordinator supervises its workers through ptrace, so a worker that is
   already traced cannot start. **`strace -f` cannot run P4 HIR sharding at
   all.**
3. **Untried in-process route.** The coordinator also lowers modules in
   process. The wa4 main-path `io-write` came at done=16, elapsed 1298 s,
   before the shard fatal at about 1457 s, and the coordinator's own stderr
   reaches the log. Tracing only the coordinator (no `-f`) avoids the worker
   ptrace conflict. That needs a `--p3b-bin` wrapper, which the workers
   re-exec as well, and only the initial thread is traced, so it was not
   attempted here.
4. `LD_PRELOAD` is not an option either. The HIR worker environment is a
   strict allowlist (`worker_hir_environment_key_admitted_v1`), and
   `ptrace_scope=1` / `perf_event_paranoid=4` rule out attaching.

Environment facts recorded inside the scope: `ulimit -n` 500000, `ulimit -u`
511827, the cache, `/tmp` and the source all on ext4 `/`
(`/dev/nvme0n1p2`, 2.5T free). EMFILE, ENOSPC and EXDEV are therefore not
plausible, and no environment or limit change is indicated.

**The same key was published later.** run1's first `io-write` was key
`dc1ff8937ce7...parser-v4.hir`, at elapsed 1122 s (about 20:13 on
2026-12-03). That exact key is present in the run1-3 cache dir with mtime
`2026-12-03 22:34:06`, so an entry under the same key was published 2h20m
later in the same run, probably by another process. The bytes are not
proven equal, and this does not show that an immediate same-process retry
succeeds. It makes a deterministic, content-determined codec rejection
unlikely. The non-fatal fallback is what unblocks P4; the retry is a cheap
extra. What remains is a transient native
refusal, or a nondeterministic in-process one (an allocation failure in the
UTF-8 round trip of `file_atomic_write_encoded_text`, or a null handle at the
`rt_file_atomic_write` text crossing). strace could not have split the
in-process family anyway.

## Fix (work/hir-cache-publish-fix-20261204)

- `driver_hir_cache.spl`: the atomic publication is retried once, at the
  write call only. The success path is unchanged: one call, no extra encode
  or decode. A persistent failure stays `io-write`, so the warm receipt
  parser, the summary and existing specs are unaffected, and it now records
  `io_class=codec|native`. That class appears in the summary and in the
  first `store failed at write (native|codec)` line.
- The per-store refusal reason (`_hir_cache_store_reason`) is reset at each of
  the three store entries. Early refusals that set no reason (parser record
  invalid, store not enabled) are no longer classified by an earlier
  `io-write`. `_hir_cache_last_reason` still names the last failure for the
  end-of-build summary.
- `driver_hir_pipeline_lowering.spl`: every primary-store or archive refusal
  in a shard worker now finishes PASS+UNCACHED (status 3), as the codec branch
  already did. The main build lowers the module, and
  `hir_shard_store_refusal_note_v1` names the class and the retry. A single
  publication failure can no longer cancel the pool.
- `file_ops.spl`: `file_atomic_write_status` (0 ok, 1 codec, 2 native) keeps
  the split that `file_atomic_write` collapses to `false`. It uses explicit
  returns (no nested `match` value join). The same shapes, built natively
  with the P3b builder (`--backend=llvm`), print the expected class and
  retry count.
- **Visibility limit:** a shard worker's stderr is not transported on this
  host. No worker `[hir-shard] ...` note appears in any of the four P4 logs,
  so the worker-side note is not visible there. The class is visible through
  the main build: after the fallback it re-lowers and re-stores the same key,
  and if that publication also fails, its summary and first-failure line
  carry `io_class=`.
- **Not covered:** errno. `rt_file_atomic_write` returns a bool in both
  runtimes, and a new or changed `rt_*` would also need a Rust-seed twin
  (rt dual-implementation gate). If the next P4 run reports
  `io_class=native`, that is the next step. If it reports `io_class=codec`,
  instrument `file_atomic_write_encoded_text` instead.

Spec: `test/01_unit/compiler/driver/hir_cache_store_publish_retry_spec.spl`,
red 1/4 to green 4/4 on `bin/simple` (seed), under an 8G scope. It covers
the native failure (retry counted once, `io_class=native`, a note that says
UNCACHED), the reset (a parser-record refusal after an `io-write` is not
I/O), a negative case (a tampered entry is still rejected on load) and the
lowering contract. `hir_cache_store_failure_reported_spec`,
`cache_relaunch_eviction_reuse_spec` and `hir_cache_concurrent_store_spec`
still pass. `test/02_integration/compiler/driver/hir_shard_scope_reclaim_spec.spl`
is updated to the new contract (a blocked entry builds and runs, and the main
summary names `io_class=native`). It needs a rebuilt pure-Simple `SIMPLE_BINARY` and was not run here.

## Errno instrumentation (work/atomic-write-errno-20261204)

The "Not covered: errno" gap above is closed. Every atomic-write lane (C
`spl_file_atomic_write_data`, Rust runtime `atomic_write_path_bytes`, Rust
interpreter `atomic_write_file` / `_mode`) clears a thread-local failure word
when a write begins and sets it on each failure path
(`domain << 40 | step << 32 | errno`). `rt_file_atomic_write_last_error() -> i64`
reads it; `std.nogc_sync_mut.io.file_ops.file_atomic_write_last_error()`
decodes it. The bool ABI is unchanged. A native refusal now prints e.g.
`[hir-cache] store failed at write (native) step=rename errno=21 (EISDIR: is a directory)`,
the shard note says `(io-write, native writer step=... errno=..., retried once)`,
and a refusal the retry masked prints
`[hir-cache] publish retry succeeded after native refusal step=...`. A P4 run
whose seed and runtime were rebuilt from this tree names the step and errno
directly (bootstrap rebuilds the seed when its inputs change, unless
`SIMPLE_ALLOW_STALE_RUST_SEED=1`). An older binary interpreting this driver
raises `unknown extern function: rt_file_atomic_write_last_error` on a native
refusal. The OCI journal
(`write-failed` step) is not wired: its spec pins the exact step strings.
