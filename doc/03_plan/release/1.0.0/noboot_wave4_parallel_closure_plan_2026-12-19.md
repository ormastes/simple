# Wave 4 Parallel No-Bootstrap Bug Closure Plan (2026-12-19)

- **Branch:** `release/1.0.0`
- **Base SHA:** `7726ee7d0950cf0ff3dede4ad64dfbe0dfe880da`
- **Coordinator branch:** `work/rel100-noboot-w4-parallel-closures-20261219` (`/home/yoon/dev/simple-wt-w4-coord`)
- **Host environment:** `thor` (`linux_aarch64_thor`, `Linux thor 6.8.12-1021-tegra aarch64`)
- **Pure-Simple runner:** `timeout 60 env SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test <spec> --mode=interpreter`
- **Artifact digest:** `sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`
- **Open PR checked for overlap:** `#18637` (`work/wavec-w1-seed-runtime-p1-20261219`) — zero overlap with Wave 4 targets.

## Disjoint Lanes (18 Bugs)

### Lane W4-A (`/home/yoon/dev/simple-wt-w4-A`, `work/rel100-w4-lane-A`) — 6 bugs
1. `cuda_optimizer_surface_owner_2026_10_10`
2. `cuda_port_imported_method_surface_type_owner_2026_10_16`
3. `web_render_glyph_run_over_512_device_px_not_painted_2026-11-28`
4. `nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01`
5. `os_crypto_jit_unresolved_symbol_rootcause_2026-07-30`
6. `pure_simple_string_fixed_unicode_escape_literal_2026_11_14`

### Lane W4-B (`/home/yoon/dev/simple-wt-w4-B`, `work/rel100-w4-lane-B`) — 6 bugs
1. `bare_enum_pattern_binding_in_compiler_2026_10_14`
2. `enum_named_payload_default_dropped_2026_10_16`
3. `gzip_optional_collection_payload_provenance_2026_10_21`
4. `gzip_untyped_reader_byte_array_text_dispatch_2026_10_21`
5. `match_nil_subpattern_requires_declared_optional_slot_2026-10-24`
6. `optional_try_nominal_owner_missing_2026_10_21`

### Lane W4-C (`/home/yoon/dev/simple-wt-w4-C`, `work/rel100-w4-lane-C`) — 6 bugs
1. `method_call_on_result_returns_garbage_sentinel_2026-09-06`
2. `jit_comprehension_fallback_interprets_whole_program_2026-11-06`
3. `native_xxh3_40x_slower_than_runtime_perf_2026-10-27`
4. `array_eq_lowered_as_identity_compare_2026-10-25`
5. `optional_text_unwrap_truncates_at_nul_2026-10-25`
6. `doctest_surfaces_registered_but_not_executed_2026-09-19`

## Honesty & Closure Gates

- **CU-015 close evidence:** Every bug transitioned to `closed` must have `close_evidence reproducer=<spec1>_spec.spl prevention=<spec2>_spec.spl` in `bug_investigation_logs` with two distinct, existing, passing `*_spec.spl` files.
- **Tracking v2 §9:** `confidence=reviewed`, non-`unknown` applicability (`root_owner_ref` + `review_ref` if `common`), `>= 1` acceptance criterion, valid `pass` receipts (`executed_count > 0`, zero active `fail` receipts), `bug_disposition=fixed` (or `wontfix`), primary status `closed`, and matching `.md` doc status if present.
- **No fake closures:** Any item requiring bootstrap, rebuilt seed/native binary, native perf timing, or unavailable OS/HW stays honestly `verification_pending` with fresh `2026-12-19` receipts/logs and explicit blockers.
- **Untouched DB roots:** Never edit `doc/08_tracking/bug/bug_db.sdn` or `doc/08_tracking/todo/todo_db.sdn`.
- **SDN sealing:** Every edited `.sdn` is resealed via `scripts/check/reseal-sdn-crc32.shs`, staged via `git add -A doc/08_tracking`, and verified to have exactly `1` `.xxh3_*.csm` sidecar tracked in git.
