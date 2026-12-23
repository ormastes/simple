# The array check remembers only one array per thread

**Bug ID:** `array_check_one_recent_member_per_thread_2026-12-23`
**Status:** open (P1)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/runtime/runtime_native.c`
**Reproducible by:** `src/runtime/test/rt_array_recent_members_selfcheck.c`
**Shard:** `doc/08_tracking/bug/db/array_check_one_recent_member_per_thread_2026-12-23.sdn`

## Description

Every typed array access checks that its handle is a live registered object. With more than one thread, or
on a host without `__libc_single_threaded` (Windows), a thread remembered one member. A loop over two or
more arrays therefore searched the shared table on every access.

## Fix

16 entries per thread, chosen by address bits 4 to 7. An entry only repeats an earlier YES of the table and
holds the shard's `erase_epoch` read before that search; every removal raises the epoch before the object
can be freed. The tag, header, kind and `len <= cap` tests run on every access as before. A slab float has
no table entry and its release raises no epoch, so it is never remembered.

## Evidence

- `rt_array_recent_members_selfcheck.c`, 100,000 accesses to three arrays with a second thread alive:
  100,000 table lookups before, 0 after.
- Linux (glibc 2.39, clang 18): passes, also under the thread sanitizer, 3 runs, no warning. Without the
  epoch comparison it fails and the sanitizer reports use after free; with slab floats remembered it fails.
- Speed there, 15 pairs, middle value, ns per access, before / after. One thread: 1 array 3.36 / 3.37,
  3 arrays 4.97 / 4.90, 8 arrays 16.92 / 17.20, 64 arrays 16.77 / 17.13. Two threads: 12.91 / 4.48,
  28.70 / 4.47, 28.22 / 4.50, 27.91 / 29.27. So 64 arrays in turn are about 5 % slower with two threads.
- Web renderer on Windows, 1440 x 920, only this object exchanged, pictures equal, 3 runs, middle value,
  first / second frame in s: 6.65 / 2.40 -> 4.19 / 1.42, 5.06 / 1.85 -> 3.18 / 1.12, 7.33 / 2.68 -> 4.65 / 1.57.

## Remaining

- Two arrays whose addresses share bits 4 to 7 replace each other; such a loop is as slow as before. Three
  arrays at random addresses share an entry in about 18 % of runs.
- `rt_typed_words_hot_path_selfcheck.c` case 8 expected table searches once a second thread exists. It now
  expects none for a repeated read; its refusal checks are unchanged.
