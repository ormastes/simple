# Native: min/max of an empty list stops also where the result is tested

**Status:** verification_pending
**Severity:** P1
**Found:** 2026-12-24

`xs.min() ?? 0`, `if val m = xs.min()` and `xs.min().is_none()` stopped the program on an empty list, while `first` and `last` were absent there.

Repaired by `min()`/`max()` as `T?`: commit ce924b7b168, decision 45. An untested binding still stops, as for `last()`.
