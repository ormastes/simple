# Native bounded no-follow read reports an empty file as unreadable

- **Status:** open (runtime wrapper); caller worked around
- **Found:** 2026-12-23, media editor built with release rc-1.0.0-rc.82

`file_read_regular_no_follow_bounded_bytes(path, max)` on a zero-byte regular file:

| Engine | Result |
|---|---|
| interpreter, JIT | `Ok([])` |
| native binary | `Err("... failed (...)")` |

`strace` shows the open, fstat (size 0) and read all succeed. `_finish_bounded_no_follow_bytes`
in `src/lib/nogc_sync_mut/io/file_ops.spl` then sees no content and no "empty" failure code.

Workaround: the media editor keeps no file for empty content.
