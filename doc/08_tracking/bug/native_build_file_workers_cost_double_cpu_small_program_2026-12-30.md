# A small native build needs twice the CPU time with one process per file

- **Date:** 2026-12-30
- **Status:** partly fixed (2026-12-31): 30 % less CPU time, the rest is listed below
- **Severity:** Medium. Slower builds; the output is right.
- **Area:** `src/app/cli/native_build_main.spl` (file workers)

## Measurement

One compiler binary (built from `1e1dbaebd9c` plus one local commit), copied
under two names. `self_exe` in that source finds the compiler only when the file
is named `simple` (or `simple-runtime`, `simple-debug`). With another name it
finds nothing, and the build runs in one process.

Program: the JSON test program, 7 modules. `native-build --release
--entry-closure`, new cache for each build, the two names in turns, one build at
a time by this test (other work ran on the host).

| Mode | Limit | CPU time | Wall time | Peak memory of the largest process |
| --- | --- | --- | --- | --- |
| one process | 6 GB | 48, 49, 49 s | 50, 49, 50 s | 993 MB |
| one process per file, 1 worker | 6 GB | 112, 111, 115 s | 112, 111, 157 s | 941 MB |
| one process | 14 GB | 50 s | 51 s | 991 MB |

So one process per file costs 2.3 times the CPU time here. With a 14 GB limit
and 4 workers, a later compiler (`06f2ea3459c`) needed 140 s of CPU time and 89 s
of wall time. That is one run of another binary, so it is not a clean comparison.

## What changed, and what did not

PR #22420 made `self_exe` read `/proc/self/exe`. Compilers with another file name
now use one process per file too. An installed compiler is named `simple` and
used that mode before, so its speed did not change with #22420.

## Cause

Profiled on 2026-12-30. Each worker process spent about 6.4 s of CPU time before
its first logged phase, 45 s of about 100 s for 7 modules. All of it checks the
same unchanged inputs, several times in one process:

| Work in each worker | Times | CPU time each |
| --- | --- | --- |
| SHA-256 of the compiler image (172 MB) | 3 | 0.67 s |
| Open the compile snapshot (2.7 MB manifest) | 3 to 5 | 0.35 s |
| Decode the source inventory (8.4 MB) | 1 | 0.93 s |
| Hash the source inventory again | 2 | 0.27 s |
| Visibility maps, manifest projections, bound rows | - | about 1.3 s |

## Fix

Each process still reads and hashes every input once. A later check in the same
process compares device, inode, size, mtime and ctime
(`scv/compile_blob_witness_v1.spl`, `driver_build/running_image_digest_v1.spl`).
Nothing is trusted across processes. A file changed less than two seconds before
its first check is never remembered.

ctime alone is not enough (found in review, 2026-12-31). On ext4 a program that
already has a writable mapping with a dirty page can change bytes and keep the
ctime. On tmpfs even a mapping made later can. So inventory and manifest are
remembered only on ext2/3/4 (one magic number; measured on ext4), and only when the kernel grants a read lease before the
read, which it refuses while a writer or a writable mapping exists
(`held_file_changes_show_v1`). The lease is dropped at once (under 0.1 ms). A
writer that comes in between waits that long, and its signal is redirected from
SIGIO, which would end the build, to SIGURG, which is ignored. Everywhere else
both files are hashed at each use, as before.

The first version opened the path once for each stat and once more for the read.
Renaming a parent directory away and back leaves inode and ctime of a file as
they were, so a damaged file could be remembered under the digest of a good copy
that was at its path only during the read. An attack program got 5 (manifest), 12
(inventory) and 1 (manifest rows) of 60 damaged files accepted. Now lease, stat,
read, hash and last stat use one descriptor (`scv_blob_hold_v1` to
`scv_blob_release_v1`). A later use reads no bytes: it answers from the copy
decoded from the verified bytes.

**`release/1.0.0` had this race from b0c85411cae to 9f9c352eeb8** (PR #22599 was merged at
61b0e8db, the version before this repair, 2026-12-31 01:00 UTC). The repair is PR
#22680. A compiler built between the two has the race. It needs another process that
swaps a folder of the checkout during the read; no wrong program was shown. With
the repair the same attack got 0 of 630 damaged files accepted for each of the
three targets. `blob_witness_main.spl` makes the swap at a fixed point, without
timing.

Repeated projections of the same manifest
rows were removed. The number of processes did not change.

Same program, default mode, old and new compiler in turns, 2026-12-31. Peak is
the anonymous memory of the whole process tree. Other builds ran on the host.

| Case | Runs each | CPU time before / after | Wall before / after | Peak before / after |
| --- | --- | --- | --- | --- |
| cold, 1 worker | 4 | 117.6-140.6 / 81.9-95.5 s | 108-125 / 80-109 s | 1210-1243 / 1074-1116 MB |
| cold, 3 workers | 2 | 134, 158 / 106, 94 s | 81, 89 / 60, 58 s | 1683, 1676 / 1426, 1453 MB |
| nothing changed | 1 | 10.0 / 8.1 s | 11.5 / 8.2 s | 356 / 254 MB |
| edit in a used module | 1 | 130.8 / 87.8 s | 123 / 76 s | 1503 / 1114 MB |
| edit in an unused module | 1 | 121.2 / 72.6 s | 113 / 68 s | 1556 / 1087 MB |

Program and objects were byte-identical before and after in every case, and the
build after the edit equals a cold build of the edited source. The cache has the
same size.

That table was measured before the lease rule. Two more cold pairs with
the final rule (1 worker): CPU 122.7 / 83.5 and 123.0 / 91.1 s, wall 113.5 / 76.4
and 114.0 / 110.8 s, peak 1234 / 1064 and 1197 / 1101 MB.

## Files changed during a build

One byte changed, same size, mtime restored, while the first worker ran (A, C) or
after the first check of the same process (D). Old and new compiler gave the same
result in every row.

| Case | Result, old and new |
| --- | --- |
| A: source file in the checkout | program of the unedited source; the next build has the edit, warm and cold |
| B: inventory file | refused, `inventory-generation-invalid` |
| C: all 21,935 chunks deleted | right program; the next build after an edit writes the chunks again |
| D: inventory, second use | refused, `inventory-generation-invalid` |
| D: snapshot manifest, second use | refused, `snapshot-open-inventory-mismatch` or `entry-closure-snapshot-inventory-changed` |
| D: both through a writable mapping | refused, the same messages |
| D: frozen source (and its chunk) | refused, `frozen-source-content-mismatch` |

The table is from the first version. With the repair (compiler of 9e2a35bf0c4), A
to C gave the same results again. In D for the frozen source the new compiler
once finished with the unedited program while the old one refused. Cause: the
test script edited the snapshot of another revision. Snapshots share a file
through hard links to the chunk store, so such an edit normally hits both. Case C
had deleted all chunks just before, so here each snapshot had its own file. The
reviewer of PR #22680 ran the four cells with that history:

| Edited snapshot | Old compiler | New compiler |
| --- | --- | --- |
| not used by this build | finishes, unedited program | finishes, unedited program |
| used by this build | refused, `frozen-source-content-mismatch` | refused, the same |

Frozen sources are not remembered: each load reads and hashes the file, before
and after this change. An edit after the last read of the file is not noticed
(seen with the old compiler: 31 opens, edit after the last one, unedited program).

The compiler file (new code only): writing in place is refused by the kernel, and
a changed copy moved over it is hashed again. Not tested: the runtime file, which
this change does not touch. After D the changed chunk stays in the store, so the
next build is refused too, with both compilers.

## Tests

- `test/01_unit/lib/scv/native/admission_once.shs <compiler>` (compiled code):
  hashes, same-size edit, delete and rewrite, and a change after the first
  check, also through a writable mapping. Run it on ext4;
  its header has the command for the seed. It also checks the two second rule and
  a directory swap between the first stat and the read. The old source gives `hashes=2`
  where `0` is wanted.
- `test/01_unit/lib/scv/compile_blob_witness_v1_spec.spl`: a same-size change, in
  the interpreter too.

## Still open

- Each worker still hashes the compiler image once and decodes the inventory
  once (about 1.6 s). Sharing that needs trust between processes.
- Not compared with one process per build: that mode needs the permission of the
  owner. By the table at the top (49 s) the default mode still costs more.
- Not measured: large programs, Windows, macOS, and hosts where the compiler
  image digest on disk is in use (it is refused here because the folders are
  writable by the group; the gain can be smaller there).
- On file systems other than ext2/3/4 only the compiler image gains. XFS and Btrfs
  may qualify but were not measured. Overlay could not be mounted for a test.
- A clock set back by more than two seconds between two checks was not tested.
