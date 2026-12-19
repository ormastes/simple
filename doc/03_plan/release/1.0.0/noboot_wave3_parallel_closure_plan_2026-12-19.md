# Wave 3 Parallel No-Bootstrap Bug & TODO Closure Plan (2026-12-19)

- **Branch:** `release/1.0.0`
- **Base SHA:** `0900435d3f8543b6a92f2a93b62f6c3f965bffb4`
- **Coordinator branch:** `work/rel100-noboot-w3-parallel-closures-20261219` (`/home/yoon/dev/simple-wt-w3-coord`)
- **Host environment:** `thor` (`linux_aarch64_thor`, `Linux thor 6.8.12-1021-tegra aarch64`)
- **Pure-Simple runner:** `timeout 60 env SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test <spec> --mode=interpreter`
- **Artifact digest:** `sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`

## Scope & Disjoint Worktrees

### Lane W3-A (`/home/yoon/dev/simple-wt-w3-A`, `work/rel100-w3-lane-A`) — 6 bugs
1. `native_cache_mir_fingerprint_prerequisite_blocked_2026-08-02`
2. `resource_borrow_pinning_not_enforced_2026-08-07`
3. `prelude_builtins_rebindable_by_transitive_import_2026-08-10`
4. `smf_manifest_written_but_never_verified_2026-08-17`
5. `interface_param_name_flagged_as_common_mistake_2026-12-12`
6. `parser_cli_float_lit_f64_into_text_param_2026-11-06`

### Lane W3-B (`/home/yoon/dev/simple-wt-w3-B`, `work/rel100-w3-lane-B`) — 7 bugs
1. `seed_run_public_summary_projector_cannot_order_2026-10-24`
2. `runtime_from_int_still_truncates_61bit_2026-08-17`
3. `image_wrapper_close_needs_live_handle_fixture_2026-08-07`
4. `BUG-INT-POW-NEGATIVE-EXPONENT-LANES-DIFFER-20261209`
5. `BUG-NATIVE-F32-INTERP-WIDENED-DIGITS-20261209`
6. `BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210`
7. `parser_deprecation_warnings_only_printed_under_frontend_trace_2026-12-11`

### Lane W3-C (`/home/yoon/dev/simple-wt-w3-C`, `work/rel100-w3-lane-C`) — 6 bugs + 5 read-only TODO audits
- Bugs:
  1. `native_generic_class_fn_field_unresolved_signature_2026-12-11`
  2. `cranelift_narrow_negation_zero_width_2026-11-06`
  3. `outline_block_native_prerequisites_2026_10_16`
  4. `native_tuple_array_local_text_provenance_2026-10-30`
  5. `seed_parser_anonymous_fn_same_line_closer_leaks_indent_2026-11-07`
  6. `coverage_probe_plan_skips_struct_method_decisions_2026-08-15`
- Read-only TODO audits (coordinator applies updates to `todo_db.sdn`): `#905`, `#912`, `#913`, `#506`, `#326`

## Honesty & Closure Gates

- **CU-015 close evidence:** Every bug moved to `closed` must record `close_evidence reproducer=<spec1>_spec.spl prevention=<spec2>_spec.spl` in `bug_investigation_logs`, where both specs are distinct, exist at HEAD, end in `_spec.spl`, and pass under `bin/local/simple --mode=interpreter`.
- **Tracking v2 §9:** Every `closed` bug must have `bug_classification` (`confidence=reviewed`, non-`unknown` applicability, `root_owner_ref` + `review_ref` if `common`), `bug_acceptance` (`>= 1` criterion), `bug_acceptance_receipts` (`result=pass`, `executed_count > 0`, `environment_id=linux_aarch64_thor`, `source_sha=0900435d3f8543b6a92f2a93b62f6c3f965bffb4`, `artifact_digest=sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`, `evidence_ref=doc/08_tracking/evidence/rel100_w3_noboot_2026-12-19_<A|B|C>.md`, `recorded_at=2026-12-19`, zero active `fail` receipts), `bug_disposition` (`fixed` or `wontfix`), primary status `closed`, and matching `doc/08_tracking/bug/<id>.md` status if present.
- **No fake closures:** Items requiring bootstrap, rebuilt seed, QEMU, Vulkan, CUDA, SimpleOS, or unavailable OS/HW are honestly held open with refreshed `2026-12-19` receipts and explicit blockers.
- **Minimal pure-Simple fixes:** Permitted only when cleanly scoped and proven by two distinct passing `*_spec.spl` files.
- **SDN sealing:** Every edited `.sdn` is resealed via `scripts/check/reseal-sdn-crc32.shs`, staged with `git add -A <parent_dir>`, and verified to have exactly one `.xxh3_*.csm` sidecar tracked in git.

## Coordinator Gates & Landing

1. Cherry-pick lane commits from `work/rel100-w3-lane-{A,B,C}` into `work/rel100-noboot-w3-parallel-closures-20261219`.
2. Atomically update `doc/08_tracking/todo/todo_db.sdn` only for TODOs proven 100% closable on `thor`, then reseal.
3. Run once at final HEAD:
   - `sh scripts/check/check-sdn-crc32-sealed.shs --rev HEAD`
   - `sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD`
   - `sh scripts/check/check-bug-status-consistency.shs`
   - `sh scripts/check/check-tracking-db-unique-ids.shs`
   - `sh scripts/check/check-todo-db-ids.shs`
   - `sh scripts/audit/direct-env-runtime-guard.shs --working`
   - `find doc/06_spec -name '*_spec.spl' | wc -l` (`0`)
4. Rebase onto `origin/release/1.0.0` if moved, push `work/*` branch, open PR to `release/1.0.0`, review diff/comments, post review comment, `--admin --merge`, delete remote branch, and remove all 4 temporary worktrees and branches.
