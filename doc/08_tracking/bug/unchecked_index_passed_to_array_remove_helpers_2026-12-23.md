# Helpers that pass their index to `Array.remove` without a test

**Status:** OPEN (P3, nothing to repair now)
**Date:** 2026-12-23

`remove(i)` stops the program when `i` names no element. Two helpers hand their caller's index on:

- `gc_async_mut/ui/gui_content_renderer.spl` `_forget_at`. It is reached through `_drop_at` and `_replace_at` only. Their callers pass an
  index `>= 0` from `_index`, the last index inside `while self.window_ids.len() > 0`, or an index that they read
  `self.engines[index]` or `self.window_ids[index]` with just before.
- `nogc_sync_mut/db/dbfs_driver/dbfs_driver.spl` `_dbfs_remove_inode_locked` and `_dbfs_remove_fd_locked`. All 14 calls are in
  `namespace_io.spl`. Each gets its index from a search in the same locked transaction and returns an error, or skips the call, when the
  search gives -1. Nothing changes the table between the search and the call.

So no index out of range can arrive, and the stop is right for a later mistake. No code change. This was read in the source, not run.
