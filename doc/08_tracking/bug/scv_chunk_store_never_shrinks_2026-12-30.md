# build/scv/objects/chunks never gets smaller

- **Id:** scv_chunk_store_never_shrinks_2026-12-30
- **Severity:** P2: every checkout that builds grows without limit
- **Status:** closed (P2) — fixed in source 2026-12-30, closed 2026-12-31 on Stage 2 runs; on 2026-12-31 an admitted Stage 2 that contains the repair shrank a copy of a real store from 58018 to 21968 chunks (447 MB to 225 MB) in one build.

## Cause

Each build publishes a snapshot of the sources. Its files are hard links to `build/scv/objects/chunks/<digest>.blob`.
Snapshots are limited (4, `SIMPLE_SCV_SNAPSHOT_MAX`), but removing one only removed its links. No code deleted a chunk.

## Repair

When a publication evicts a snapshot, `scv_compile_snapshot_sweep_chunks_v1` deletes the chunks that no remaining
snapshot lists and that are older than the snapshot age limit (600 s). It waits until the store holds an eighth more
chunks than the largest snapshot has files, because reading the lists takes most of a second. It takes no lock and does
nothing when another live process is making a snapshot, a snapshot's list cannot be read, or the store is a managed one.
A lost race costs one rewrite: a snapshot has its own links, and a build that misses a chunk writes it again.

The sweep never works through a link: `build/scv`, `snapshots`, `objects` and `objects/chunks` must be real folders
(no symbolic link, no Windows junction), checked at the start and again before each deletion. A linked folder can be
another store, such as `.scv/objects/chunks`, whose files have the same names. A checkout with a linked `build/scv` is
therefore not swept.

A killed eviction leaves a snapshot folder without `SCV_COMPILE_SNAPSHOT` or, for a v2 snapshot, without its receipt.
Retention now removes such a folder after the same age limit, also never through a link; before, it stayed for ever and
could stop every sweep. Entries that are not named like a
snapshot are ignored. A real snapshot with an unreadable list still stops the sweep.

## Measured (Linux x86_64)

What one call leaves in a new checkout, before the repair:

| call | build/scv | files | native_cache |
|---|---|---|---|
| native-build, one-line program | 313 MB | 44307 | 0.2 MB |
| the same again | +0 | +1 | +0 |
| after an edit (also when the build fails or is killed) | +23 MB | +22350 | +0.04 MB |
| run, first call | +15 MB | +22340 | +0 |

The 23 MB are folders, lists and one inventory generation; both are limited, but only after 10 minutes.

The sweep on a copy of a real store: 58209 chunks became 21935, 607 MB became 277 MB, in 1.6 s; the 21935 left are
exactly those the 4 snapshots list.

Four processes that publish 150 snapshots each into one store (limit 1, age 2 s), two of them killed at six different
moments: no wrong file, no failed publication, abandoned staging folders removed, 138 to 306 chunks left. Without the
sweep the same work leaves about 3600.

A compiler with the repair, builds after changing 3000 files each (limit 1, age 0): 24940 to 27942 chunks, 33.4 to
39.2 s. The compiler without it adds 3000 chunks per build, 36.9 to 40.1 s. A build that was stopped while others
evicted and swept kept its snapshot byte for byte and finished correctly.

## Not repaired

- A link that is swapped in between the check and the delete right after it can still redirect that one deletion.
- Windows: chunks are read-only there and the delete does not clear that, so the sweep probably frees nothing. Clearing
  it would also unseal the snapshot files, which are the same file. Not run.
- When the live snapshots together list an eighth more chunks than the largest one, each eviction reads all lists again
  (0.8 s for a 22000-file checkout).
- The chunk writer's branch for a chunk that disappears between two checks has no test of its own; only the
  four-process run reaches it.
- A snapshot past the age limit can be evicted between the moment a new build selects it and the moment that build
  writes its lease. Seen only with age 0. 2026-12-31: a build was stopped between publish and lease while a second build ran. With
  age 0 it lost its snapshot and ended with rc 1 (`snapshot-open-inventory-mismatch`) in 3 of 3 runs; with the default
  age of 600 s it kept it and succeeded in 2 of 2. One unforced failure (rc 1, one of two parallel builds, age 0, log
  lost) fits this but was not seen again in 35 parallel pairs. A build whose snapshot file is
  missing or changed stops with an error (`entry-closure-selection-invalid`, `frozen-source-content-mismatch`).

- A one-line program still gets a snapshot of all of `src` (22342 files, 273 MB for the first one).
- `file_worker_incremental_dirs_never_removed_2026-12-30`,
  `test_command_snapshots_test_tree_before_tool_check_2026-12-30`.
- Stores that already exist shrink at their next eviction, not before.
- File systems without hard links, macOS and Windows were not run.
