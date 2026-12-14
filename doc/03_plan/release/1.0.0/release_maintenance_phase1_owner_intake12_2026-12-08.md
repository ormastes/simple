# Release 1.0.0 phase 1 — nine exact canonical registrations from intake12 (3 source-drifted holds excluded, 2026-12-09)

Current transfer base `b7ac888e11969aa41964e71bd56e794b81ba78e3` (`release/1.0.0`). From the prior 12-candidate intake (`23d0bf84c97b96714cf1cf7238ce5ffe9124ea78`, originally staged on `c12ecb744a8fc7325af41450996c73602618aa2a`), three records failed current-source anchor-blob revalidation and are **excluded** pending current-source owner re-review:

- `seed_interp_dict_remove_is_o_n_2026-11-06` (`src/compiler_rust/compiler/src/value.rs`: `fb07a19082ab50d33f46fe9ad15f2c283ae59e6d` -> `a86b02a3388e37ee952c2bd78cffb60276a96667`)
- `enum_match_all_returns_merge_2026_11_06` (`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`: `30b760d2ae59e7d597a543a029f452101ab4b923` -> `b505b313d5c43d9c94ee940e6e22ea92a21e5c4d`; `src/compiler/50.mir/_MirLowering/function_lowering.spl`: `50e0595d0ecb226dab867b79a0fe2498172f2081` -> `d1b0fea39a11cab7bad56196306dd3ee53812670`)
- `trait_binder_reported_as_undeclared_import_2026-11-17` (`src/compiler/20.hir/hir_lowering/_Items/module_import_registration.spl`: `ee9ef6c8cb819266c2c857c23fc49a694ef9f042` -> `e0ad10dee93b75e81e2c8bb80e85f0d1696b3d87`)

Nine records remain and are landed on `b7ac888e11969aa41964e71bd56e794b81ba78e3`: seven preexisting exact bug documents with unchanged source/test anchor blobs and two newly added P2/open measured maintenance proposals under TODO 957 (`compiler_cli_sync_io_import_ratchet_overruns_2026_12_07` and `windows_bug_shard_owner_check_perf_2026_12_07`). All 9 landed records are P2, all OPEN with historical evidence qualifiers, and none overlap with existing `doc/08_tracking/bug/db/`, `doc/08_tracking/bug/bug_db.sdn`, or the `owner16` (`ea9100d1`) registrations.

- [Applied manifest](inputs_2026-12-07/metadata_lane_intake12_apply_manifest.sdn) records the exact 9 admitted registrations, document digests, and matching anchor blobs on `b7ac888e11969aa41964e71bd56e794b81ba78e3`.
- [Exact owner input rows](inputs_2026-12-07/metadata_lane_intake12_apply_rows.sdn) contain only the 9 admitted P2/open records (excluding the 3 source-drifted holds).
- [Explicit source-drift holds](inputs_2026-12-07/metadata_lane_intake12_apply_holds.sdn) preserves all 6 held identities (the 3 prior holds plus the 3 newly excluded current-source holds) requiring owner re-review. No record is inferred closed, fixed, or verified.

## Current transfer delta (9/12 landed on `b7ac888e11969aa41964e71bd56e794b81ba78e3`)

- Added 9 canonical shard `.sdn` files and 9 `.csm` seals in `doc/08_tracking/bug/db/` (18 files), plus 2 new TODO 957 bug proposal `.md` files (`doc/08_tracking/bug/compiler_cli_sync_io_import_ratchet_overruns_2026_12_07.md` and `doc/08_tracking/bug/windows_bug_shard_owner_check_perf_2026_12_07.md`) and 5 plan/manifest files (25 files total).
- Excluded the 3 source-drifted `.sdn` shards and `.csm` seals listed above.
- Frozen legacy `doc/08_tracking/bug/bug_db.sdn`, all 7 preexisting bug documents, and all preexisting shards/lifecycles are unchanged.

## Historical pinned archival context (2026-12-08 on `c12ecb74`)

The archival 12-candidate intake (`23d0bf84c97b96714cf1cf7238ce5ffe9124ea78`) previously recorded a pinned-fixture checker run (`765 -> 755` over the merged ordinary10 fixture + 26 tracking paths: 603 -> 593 unregistered bug documents, 162 -> 162 bug rows without exact documents; see [independent remaining queue](inputs_2026-12-07/metadata_lane_intake12_independent_remaining_queue.sdn)) and a terminal full canonical owner verification on staged tree `85327a64e1e1e93481dfa9bc07e753f08a7b39d7` (`PASS — 1218 shards checked, 0 offenders`, 2026-12-08). Those archival counts and logs are bound to the historical `c12ecb74` 12-candidate staging tree and do **not** represent 12/12 landing on `b7ac888e11969aa41964e71bd56e794b81ba78e3`, where only the 9 non-drifted registrations landed.

Original archival SHA-256 provenance (`2026-12-08`, prior to current-base 3-hold exclusion):

- Latest preflight (one hold): `dfbb18f744a3098da99d7d34c1fc2ebe1e0641404aea44844ee802ab06240afd`.
- Archival 12-row applied manifest: `2f2d2c2f75f909f106ae0aac99e5a4a3a79048f9a16d12404431c7aca010f4cc` (superseded in this transfer by the 9-row manifest).
- Archival 12-row input rows: `aa58b240242de8d2cac66fd01aeef3818f762305f64b0f84493e727f914c14c3` (superseded in this transfer by the 9-row file).
- Archival 3-hold file: `7f5e63d5056a6cc6f5fb89dcb4b63277d0bf04e61f02f6bae968db726aec9f5e` (superseded in this transfer by the 6-hold file).
- Canonical owner delta proof (archival 12): `9b6a77bdd7bd499b4de45cd96717dc07c0af5ac849771d27612b7945df7d0d3a`.
- Targeted canonical seal log (archival 12): `cc6f9b7f5f6567b697cb47fde38fbe386b283516357213e6ee7c078581ce1f10`.
- Pinned checker before log: `1b854e48b8aec332e28800b40edf3c334bf2953f00dd7fa53f71bf0b36e7fe31`.
- Pinned checker after log: `aedaf9637f496c853440fd376e48c5c8f4cfcbc48d84476e00249300e5954dce`.
- Remaining queue: `6a60d9ec6c9d2cb51c5908c80009842917e5e3d9020d386e0ab9bb1b33118784`.
- Archival `full_owner_check.log`: `cf4b1561f039e70705d5ed708273d96910bbf5d4247e8a85144d482ab8ff5781`.
- Archival `full_owner_check_run.txt`: `2e21d593a2b6215fb4d71c6343e8b6cb65ef93862bc119f2e6dac8a50b66ca5f`.

No executable/source or guard policy change, no new test execution, no severity promotion beyond independent review, and no publication.
