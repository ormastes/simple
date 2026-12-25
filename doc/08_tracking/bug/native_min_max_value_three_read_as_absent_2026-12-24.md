# Native: min/max with the value 3 on [u32] and [u8] is read as absent

**Status:** verification_pending
**Severity:** P1
**Found:** 2026-12-24

The value 3 has the bits of the nil word. `val m = xs.min()` on a `[u32]` or `[u8]` whose smallest element is 3 was taken for an absent value.

Repaired by `min()`/`max()` as `T?`: commit ce924b7b168, decision 45. Spec: array_accessor_absent_native_spec, fixture minmax.
