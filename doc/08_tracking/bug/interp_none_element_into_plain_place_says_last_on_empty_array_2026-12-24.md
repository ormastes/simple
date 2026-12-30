# Interpreter: a None element read into a plain i64 place stops with 'last on empty array' although the array is not empty

**Status:** FIXED 2026-12-26 (P3) — plain places and casts on stored `None`/`nil` elements from `first()`/`last()`/`pop()` now report `<method>: element is None` while genuinely empty arrays retain `<method> on empty array`.

Review 150, second round (reviewer a5cba, on 6d117862bf8), not rerun here: with xs: [i64?] whose last element is None, a cast of xs.last() or putting it into a plain i64 place stops on the interpreter with the message 'last on empty array'. The stop is right, the text is misleading: the array has elements, the one read is None. Wanted: a message that says the element is None.

## Evidence

2026-12-24: named in review 150, second round; the programs are the reviewer's (build/probe/r150_spec.spl in tree simple-rev91-c21f). The file named is where last() is built in, not a located cause.
