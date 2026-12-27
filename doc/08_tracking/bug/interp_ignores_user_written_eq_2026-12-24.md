# Interpreter: == on a class ignores a user-written __eq__

**Status:** fixed (2026-12-27, wave4b-hir-interp)
**Severity:** P2
**Found:** 2026-12-24

A class with its own `__eq__`: native code calls it, the self-hosted interpreter compares without it, so the two lanes can answer differently.

Found while the class equality warning was repaired (2a5c2b50cb8). Not traced.
