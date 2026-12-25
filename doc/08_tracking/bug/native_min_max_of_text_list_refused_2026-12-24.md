# Native: min/max on [text] is refused

**Status:** verification_pending
**Severity:** P2
**Found:** 2026-12-24

The interpreter gave the smallest text, native code refused the program at compile time.

Repaired by `min()`/`max()` as `T?`: commit ce924b7b168, decision 45. Elements without an order (bool, structs) are refused in both lanes.
