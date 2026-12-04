# SCV snapshot staging directory removed before the first chunk write (P4, empty chunk store)

Status: OPEN. Found 2026-12-01 while running the Enrolled-Linux-Host guest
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
