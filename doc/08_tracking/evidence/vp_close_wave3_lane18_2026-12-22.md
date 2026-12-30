# Wave 3 Lane 18 — Fix & Close P2 `scv_identity_split_takes_live_path_2026-12-22` (`2026-12-22`)

- **Host:** `linux_aarch64`
- **Base SHA:** `ad070120d7e66ea9e2808c1d542b3a056e218800`
- **Fix SHA:** `859142b7e38149ec40b5a4655bb43ae71cc3863f`
- **Seed binary:** `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Root Cause & Fix

- `scv_identity_correct_split` (`src/compiler/80.driver/scv/identity_corrections.spl`) checked `scv_metadata_path_safe(path)` for `path_a` and `path_b` without checking whether another live id already held either path (unlike `scv_identity_correct_link`). Added the matching `scv_identity_lookup_by_path` refusal (`holder != "" and holder != file_id`), preserving valid self-splits where one half retains `file_id`'s own path.
- `_scv_identity_assign` (`src/compiler/80.driver/scv/identity.spl`) added a defense-in-depth guard (`if split_id != "" and id != "": return []`) before `_scv_identity_reserve` and `scv_write_text`, guaranteeing zero store writes even on a direct `scv_identity_split_rows` call.

## Verification (`--mode=interpreter`, seed `8fa24ec3f70f`)

| Check | Result |
|---|---|
| `test/02_integration/app/scv_identity_corrections_spec.spl` | `7/7 PASS` |
| `test/01_unit/compiler/driver/scv_identity_split_live_path_prevention_spec.spl` | `2/2 PASS` |
| `test/01_unit/lib/scv/lifecycle_identity_spec.spl` | `3/3 PASS` |
| `scripts/build/build-carbon-libs.shs --check-versions` | `PASS` (`version_bump_required: 0`, 16 packs valid) |
