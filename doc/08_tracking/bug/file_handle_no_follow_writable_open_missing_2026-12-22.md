# `FileHandle` has no no-follow open for writing

**Status:** OPEN (P3)
**Date:** 2026-12-22

`FileBlockDevice.open` checks that the path is a regular file and then opens it with
`FileMode.ReadWrite` (`O_RDWR | O_CREAT`). Between the two steps:

- a link swapped in is followed;
- a deleted file is created again, empty. The open then fails, but the empty file stays.

`FileHandle.open` has four modes in both runtimes: read, write, read-write-create and append.

**Needed:** a read-write mode that neither creates nor follows (`O_RDWR | O_NOFOLLOW`), in the C
and Rust runtimes. An exclusive create mode would also let `FileBlockDevice.create` work on
Windows, where an open file is not expected to be movable (not tested).

Found by reading the code; the race was not reproduced. `create` is not affected.
