# FAT32 lookup ignored root directory entries after the first cluster

Status: fixed in source; checked on the seed interpreter only.

## Symptom

On a mounted volume, a file listed in the second or later cluster of the root
directory was reported as missing.

Replacing `/SERVER.DB` was the worst case. If its entry was in the second
cluster, the replacement returned success but added a second `SERVER.DB` entry.
The old entry comes first in the directory and still pointed to the old data.
If the root clusters were not adjacent, the replacement failed with an I/O error
before writing anything.

## Cause

- `mount` caches only the first root cluster, and `resolve_path` never looked
  further.
- `_atomic_replace_at_locked` calculated the sector of a free entry as if the
  root clusters were adjacent.

## Fix

- When the cached part has no match and does not contain the end marker,
  `resolve_path` reads the whole root directory and its cluster chain.
- The free entry's sector is taken from the cluster chain.
- Lookup can now fail with a read error, which the replacement would have taken
  for a missing database. Before adding an entry, it refuses with an I/O error
  if the raw directory data already holds the name, or if the new entry could
  not be found again after a broken long-name sequence.
- A temporary file with a long name is refused. The replacement deletes only the
  short entry, and the long-name entries left behind hid every later file. This
  could already happen before this fix.

## Evidence

`fat32_atomic_replace_transaction_spec.spl` runs the replacement on an in-memory
disk (19 of 19). They cover adjacent and separate later clusters, two
replacements in one mount, read errors during lookup, and broken long names. This is the first behavior test of
the replacement transaction; the wiring spec checks source text only.

## Remaining

- `open` and `stat` without a device still search only the cached
  cluster. `open_at` and `stat_at` use the fixed lookup.
- A lookup that misses the cache reads the whole root directory each time.
- Volumes that already hold two `SERVER.DB` entries are not repaired. Lookup
  returns the first, older one.
- Stale bytes after the directory's end marker can become visible when a new
  entry takes the marker's slot. This is older than the fix.
- A volume label of `SERVER.DB` makes the first replacement fail.
- Not yet run natively or in QEMU.
