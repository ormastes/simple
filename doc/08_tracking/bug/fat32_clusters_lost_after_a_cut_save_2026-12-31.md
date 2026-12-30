# FAT32: a power cut in a save leaves clusters that no file uses

**Date:** 2026-12-31. **State:** open, no repair yet. **Severity:** low: space is
lost, no content. **Code:** `src/lib/nogc_async_mut/fs_driver/fat32_*.spl`.

## What happens

A safe replace writes the new content to a new file, flushes it and renames it
over the old one. The clusters of the new file are marked as used in the FAT
before its directory entry names them. A cut in between leaves them used, and no
file owns them. The driver never frees them.

## Measured

A small SimpleOS kernel (arm64 in QEMU, simple-os cfaf73a7, library at
aa500b8c2d654) saved one file of 17 bytes to 5.9 KB again and again. QEMU was
killed 8 times in or beside a save. After that:

- 25 clusters of 512 bytes (12.5 KB) are used and belong to no file
- both FAT copies are equal, every file is whole
- `fsck.fat -n` counts 258026 free clusters, the FAT has 258001

One cut can lose at most the clusters of the file that is being written: for a
4 MB upload that is 4 MB. The loss adds up over many cuts.

## Proposal

The mount already knows the case. `fat32_finish_cut_renames` searches the whole
tree when the volume is marked as not clean. Its comment says that clusters
without a file can be left, and it leaves them to a disk checker.

1. In the same search note every cluster that a file or a folder uses, one bit
   for each (32 KB for the 258,078 clusters of this disk).
2. Free what the FAT has as used and no file reaches, in both copies.
3. Only when the search saw every folder without an error. With one unreadable
   folder nothing may be freed: its files would lose their data.
4. Clusters marked as bad stay.

Questions to answer first:

- **When is a volume marked?** Today only a rename marks it. A cut in a plain
  write or upload leaves it "clean", so the next mount does not search. Marking
  at the first change after a mount costs one more write there, and one at a
  clean unmount.
- **How long does it take?** The search has to follow each chain and read the
  whole FAT: 258,078 entries are 2,017 sectors, and the driver reads one sector
  for each request. Measure this on a full disk before it goes into a boot.
- **The "searched" note.** The mount writes a note into FSInfo so that it does not
  search twice. A volume that already has the note keeps its lost clusters.

## Test for the repair

The power goes at each single write of a save and of an upload. After the next
mount: free entries in the FAT plus used clusters of all files equal the size of
the disk, all files are whole, and an unreadable folder frees nothing.
