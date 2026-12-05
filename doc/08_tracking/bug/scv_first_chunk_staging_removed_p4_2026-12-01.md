# SCV snapshot staging directory removed before the first chunk write (P4, empty chunk store)

Status: FIXED IN SOURCE on `release/1.0.0` by `f763c570503` (2026-12-04 section
below); not yet re-run on a binary built from that source. Still OPEN for the
clean-P4 tree `fb57212a678`, which predates the fix. Found 2026-12-01 while running the Enrolled-Linux-Host guest
specs. Workaround: `ORCH_SCV_PRESEED=1` in
`scripts/check/check-linux-orchestrator-host-qemu.shs`.

## Binary

P4 diagnostic binary, hand-packaged by the Rust seed interpreter. It carries
#13146, #13194, #13235 and #13266 as `@workaround` backports:
`/home/yoon/dev/p4-lane-20261130/handlink/final5/rel/simple` (aarch64 Linux,
RUNPATH `$ORIGIN/lib`), sha256 `ca27041ca6a3…`.

## Observed

From a fresh `release/1.0.0` worktree at `f47ed73a8d1` whose
`build/scv/objects/chunks/` is empty, both `simple run h.spl` (a hello world)
and `simple test tiny_spec.spl` exit 1 with:

```
SCV-E-ADMISSION: snapshot-chunk-publish-failed:src/app/__init__.spl
```

The same failure follows a fresh `git init` + commit of a `git archive` subset.
Without the commit, the run fails earlier with
`source-inventory-root-not-git`, which is the expected refusal.

`strace -f -e trace=mkdirat,unlinkat,openat` shows the following sequence. The
staging directory is created and then removed, and the first chunk is then
created inside the removed directory:

```
mkdirat(".../build/scv/snapshots/.tmp.3737595.-b44e735cb891", 0700) = 0
openat(".../build/scv/snapshots/.tmp.3737595.-b44e735cb891", O_DIRECTORY) = 3
unlinkat(".../build/scv/snapshots/.tmp.3737595.-b44e735cb891", AT_REMOVEDIR) = 0
openat(".../src/app/__init__.spl", O_NOFOLLOW) = 3
openat(".../objects/chunks/sha256_b67fe214….blob", O_RDONLY) = -1 ENOENT
openat(".../.tmp.3737595.-b44e735cb891/.scv-chunk-sha256_b67fe214…", O_CREAT|O_EXCL) = -1 ENOENT
```

The failing call is `file_create_excl(staged_path)` in
`scv_compile_snapshot_write_chunk_v1` (`src/lib/scv/compile_snapshot.spl`). It
fails because the staging directory that `secure_temp_dir_raw` returned is gone.

## Discriminating check

Copy `src/app/__init__.spl` to
`build/scv/objects/chunks/sha256_<its sha256>.blob` (mode 0444) and rerun. The
run then succeeds (`hi`, rc=0, 24.6 s, max RSS 1.49 GB) and publishes about 20k
chunks. Those later writes use the same staging path, so whatever removes the
directory runs only when the chunk store is empty or the first entry's chunk
is missing. Which of the two conditions it is has not been separated.

## Suspects (not confirmed)

- The dead-PID staging reaper (`compile_snapshot_retention_v1.spl`, `.tmp.<pid>.` parse) may treat the
  process's own directory as foreign: a `getpid` mismatch, or a wrong parse of
  the `-`-prefixed suffix.
- `secure_temp_dir_raw` may return a path that its runtime has already
  cleaned up.

These are separate from `scv_chunk_publication_concurrent_reader_2026-10-05.md`,
which is a publication race on an existing final path.

## Reaper confirmed: owner PID parsed as 8x (2026-12-04, DIAGNOSTIC P4)

Same binary (`final5`, exe sha256 `ca27041c…7f84`), fresh `release/1.0.0`
worktree at `209a01688b9`, empty chunk store. Tracing `kill` and `getdents64`
as well shows the removal is the dead-PID staging reaper reading our own
directory:

```
mkdirat(".../snapshots/.tmp.3875870.-4a24da034c1c", 0700) = 0
getdents64(<snapshots>) ...                    # scan of snapshots/
kill(31006960, 0) = -1 ESRCH                   # 31006960 == 8 * 3875870
unlinkat(".../snapshots/.tmp.3875870.-4a24da034c1c", AT_REMOVEDIR) = 0
```

The owner PID taken from the `.tmp.<pid>.` name reaches `kill` as `pid << 3`
(a tagged-integer value never untagged), so `owner_pid != self_pid` and
`process_exists` is false, and the process reaps its own staging directory.
In this binary the reaper scan runs AFTER the staging mkdir, so its self-PID
guard (39faf6bdd6a) is defeated by the 8x value. Current source runs
`scv_compile_snapshot_recover_v1` BEFORE `secure_temp_dir_raw`, which removes
this trigger; the 8x parse itself is a native tagged-int defect and is not
proven fixed (check on the clean P4, TODO 508). `ORCH_SCV_PRESEED=1`'s
one-chunk seed still works around it on `final5` (re-verified: admission
passes and the run reaches HIR).

## Root cause located: `parse_i64()` + `!` passes the tagged word (2026-12-04)

The 8x is a code-generation defect in the reaper as `final5` compiled it. It is
not a defect in the directory name or in `getpid`. The name is written correctly
by `src/lib/scv/compile_snapshot.spl:996`
(`secure_temp_dir_raw(staging_parent, ".tmp.{rt_getpid()}.")`). The strace shows
the real pid in the `mkdirat` path.

`final5` (exe sha256 `ca27041ca6a3…7f84`, `lib/libsimple-std.so` sha256
`cfb557b6bc8c…6dc7`) has no `_scv_parse_nonneg_i64_v1` symbol. Its
`lib.scv.compile_snapshot_retention_v1.scv_compile_snapshot_recover_v1` (at
`0x187e00c`, disassembled with llvm-objdump) is the older source,
`val owner_pid = parts[2].parse_i64()` followed by `process_exists(owner_pid!)`:

```
187e468  bl rt_string_parse_int     # returns a TAGGED int (n << 3) or NIL, not an Option box
187e474  bl rt_is_some
187e4fc  bl rt_unwrap_or_self       # `owner_pid!`: not an Option handle -> word returned unchanged
187e52c  bl ...process_ops.process_exists   # receives 8 * pid -> kill(8*pid, 0) = ESRCH
```

`rt_unwrap_or_self` (`src/runtime/runtime_native.c:7842`) returns its argument
unchanged unless the argument is a canonical Option handle. So the tagged word
reaches `process_exists` with no `decode_runtime_value`. The whole function
(`0x187e00c`-`0x187e5f8`) has two unwraps, one for `> 0` and one for
`process_exists`. It has no `getpid` call and no self-PID compare, so `final5`
does NOT carry the 39faf6bdd6a guard. The earlier section said that guard was
defeated; it was absent. On a tree that has the guard, the 8x value would
defeat it by arithmetic. That is inferred, not observed. The `!` lowering
decodes only when the bound local is marked as a runtime value
(`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:9900-9901`). In
`final5` no decode follows the unwrap. Why the decode was skipped is not
established.

### Fix on release/1.0.0: `f763c570503`

`f763c570503` (2026-12-04, "fix str parse helpers on ARM64") replaces every
`parse_i64()` + `!` in `src/lib/scv/compile_snapshot_retention_v1.spl` with the
byte parser `_scv_parse_nonneg_i64_v1` (lines 29-44). The reaper (lines 56-57)
now uses a plain `i64`, with no Option on the path. If the bytes were ever
mis-tagged, the parser would see values above 57 and return -1. The reaper skips
-1, so a mis-tagged value now leaves the directory in place instead of deleting
a live one.

Ancestry, checked with `git merge-base --is-ancestor`:

| tree | 39faf6bdd6a (self-PID guard) | f763c570503 (byte parser) | recover before staging |
|------|------------------------------|---------------------------|------------------------|
| `origin/release/1.0.0` (`8f8c3797a67`) | yes | **yes** | yes (`compile_snapshot.spl:993` < `:996`) |
| clean P4 `simple-p4clean-src-0353b6db094` (`fb57212a678`) | yes | **no** (`:40` still `parts[2].parse_i64()` + `!`) | yes (`:996` < `:999`) |
| `final5` binary | no (absent: no `getpid` in the function) | no (no symbol; disassembly above) | no, per the strace |

The diagnostic's statement that the clean-P4 tree "already has the fixes" is
true only for the ordering. If the clean-P4 compiler drops the runtime-value
mark the same way, the reaper can still reap a concurrent sibling's live
`.tmp.<pid>.` directory. Recover-before-staging prevents only self-reaping.
Carry `f763c570503`'s retention hunk into the P4 tree, or keep
`ORCH_SCV_PRESEED=1` there.

### Same shape, not changed here

- `src/compiler/80.driver/cache/shared_generation_store.spl:376-386`:
  `owner_fields[1].parse_i64()` then `rt_process_is_running(owner_pid!)`. On an
  affected binary, a lease's owner reads as dead, so an expired lease is
  reclaimed while its owner is alive. The `expires_ns <= now_ns` gate bounds the
  damage.
- `src/lib/scv/compile_snapshot_retention_v1.spl:336`, `owner.to_i64() ?? 0`.
  This is lowered to `rt_string_to_int_lenient`, which returns a raw int and is
  pinned non-optional (`method_calls_literals.spl:5671`). It has no Option on
  the path and is not affected.

The underlying lowering gap is that a `val` bound to `rt_string_parse_int`'s
tagged result may lose its runtime-value mark, so a later `!` returns the tagged
word. It is not proven fixed or still present in current source: no self-hosted
binary built from `release/1.0.0` exists on this host to probe it with. The
deployed `bin/simple` is the Rust seed, built at
`/home/yoon/dev/simple/bin/local/simple`, 54,601,824 B, 2026-12-04 11:43. It
reports "bootstrap seed only" and lowers through Rust, not the pure-Simple MIR.
Probe on the next self-hosted binary:
`val p = "12345".parse_i64()` / `print(p!)` must print 12345, not 98760.
