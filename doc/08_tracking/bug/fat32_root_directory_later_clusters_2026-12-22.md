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

## Evidence

`fat32_atomic_replace_transaction_spec.spl` runs the replacement on an in-memory
disk (14 of 14). The three later-cluster cases cover adjacent and separate
clusters, and two replacements in one mount. This is the first behavior test of
the replacement transaction; the wiring spec checks source text only.

## Remaining

- `open`, `read` and `stat` without a device still search only the cached
  cluster. `open_at` and `stat_at` use the fixed lookup.
- A lookup that misses the cache reads the whole root directory each time.
- Not yet run natively or in QEMU.
