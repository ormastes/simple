# wm_scene_spec has 16 failing adler32/fletcher32 KAT examples: `it`-blocks spliced inside helper fns so `_abc`/`_abcd` undefined and `_empty` returns nil

**Bug ID:** `wm_scene_spec_corrupted_helper_fns_adler_crc_2026-12-17`
**Status:** closed (P3 — repaired in 6770a3497d1, closed in 0ed2c7bec0e)
**Created:** 2026-12-17
**Updated:** 2026-12-17
**File:** `test/01_unit/os/compositor/wm_scene_spec.spl` (line 56)
**Reproducible by:** `test/01_unit/os/compositor/wm_scene_spec.spl`
**Shard:** `doc/08_tracking/bug/db/wm_scene_spec_corrupted_helper_fns_adler_crc_2026-12-17.sdn`

## Description

Split from `wm_scene_web_lane_layout_scrambled_2026-07-03`.
Spec file structure is corrupted (`it` blocks sit inside `fn _empty`/`_abc`/`_wikipedia` bodies; helpers `_abc` and `_abcd` are not defined, only `_abc_first`/`_abc_rest`). Failures: semantic function `_abc` not found; `nil` forbidden by non-optional return of `_empty`. Unrelated to web layout; origin of damage likely the `test/unit` -> `test/01_unit` migration.

## Investigation Log

- **2026-12-17 (c1-web-layout):** `wm_scene_spec.spl` `executed=47`, `passed=30`, `failed=17` on the Windows seed (interpreter); 16 of 17 are these KAT examples. Fix is a spec repair, with expected values checked against zlib `adler32`/`crc32` (not re-pinned from our output).
- **2026-12-17 (upstream):** Repaired in 6770a3497d1 and closed in 0ed2c7bec0e (46/46 KAT examples green).
