# Seed: d.get(missing) is nil answers false

**Status:** open
**Severity:** P2
**Found:** 2026-12-24

`d.get("x") is nil` for a missing key is false in the seed, for i64, f64, bool, text and a class. `d.get("x") == nil` is true. Native code says true for both.

Part of the table for absent_option_equals_nil_differs_per_lane_2026-12-24. Decision 53: `is nil` means the same in every lane.
