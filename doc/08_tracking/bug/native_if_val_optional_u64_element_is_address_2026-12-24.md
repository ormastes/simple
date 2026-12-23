# Native: `if val` over an element of a `[u64?]` binds an address

**Status:** VERIFICATION PENDING (P2)
**Date:** 2026-12-24

`var p: [u64?] = [None, Some(8u64)]`, `if val v = p[1]: print "{v} {v + 1u64}"`: 192456684536609 and one more with rc.78,
197511611702001 and one more with the Stage 2 of cdc0412cf66. Release source 476aa20ce43 prints 8 9 (commit not looked for).

The search for arrays of `u64?` in src/compiler, src/lib and src/app found none. Verify with the next compiler built from release.
