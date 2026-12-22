# Wave S4 — P2 `verification_pending` Bug Drain Evidence (`2026-12-22`)

- **Lane:** S4 (`wave-f-worker`)
- **Base commit (`S_BASE`):** `f9cad8f87e6452e170d8f3ae1db2c0830dd396a1`
- **Branch:** `work/rel100-carbon-wave-s4-vp-bug-drain-20261222`
- **Host / arch:** `linux_aarch64` (NVIDIA GB10 GPU)
- **Frozen bootstrap seed:** `<tip-seed>` (SHA-256 `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`)
- **Cargo commands run:** `0`
- **Closed:** `0` / `4`
- **Held `verification_pending`:** `4` / `4`

## Per-Bug Dispositions & `tracking close --dry-run` Results

| Bug ID | Disposition | Pre-edit `--dry-run` | Post-edit `--dry-run` | Resealed `.csm` |
|---|---|---|---|---|
| `guard_wiring_optout_false_exemptions_2026-08-06` | Held `verification_pending` | `rc=1` `refused_contradictory_failure` (`rcpt_w6_l3_rem_20261218`) | `rc=1` `refused_contradictory_failure` (`rcpt_w6_l3_rem_20261218`) | `xxh3_479151a781a646e0` |
| `system_cover_gate_reports_791_legacy_feature_specs_as_failures_2026-08-04` | Held `verification_pending` | `rc=1` `verification_pending` (`crit_cover_gate_stage3, blocker:blk_p2w4_b7_stage3_cover`) | `rc=1` `verification_pending` (`crit_cover_gate_stage3:stage3_cli, blocker:blk_p2w4_b7_stage3_cover`) | `xxh3_44b1c4c788efbe11` |
| `class_field_array_dict_bracket_reads_native_unsafe_2026-11-06` | Held `verification_pending` | `rc=1` `refused_missing_evidence` (`acceptance:none`) | `rc=1` `refused_contradictory_failure` (`rcpt_s4_ratchet_20261222`) | `xxh3_cfa9bc2a166bcda9` |
| `draw_ir_producer_allocation_counter_selfhost_gap_2026-07-31` | Held `verification_pending` | `rc=1` `refused_contradictory_failure` (`rcpt_g2_stage2_draw_ir_receipt_20261219`) | `rc=1` `refused_contradictory_failure` (`rcpt_g2_stage2_draw_ir_receipt_20261219`) | `xxh3_a5195978bc4d3d54` |

## Live Check Outputs at `f9cad8f87e6452e170d8f3ae1db2c0830dd396a1`

### 1. `guard_wiring_optout_false_exemptions_2026-08-06`

- `sh scripts/check/check-guard-wiring.shs`: `FAIL` (`rc=1`, selftest `49/49`, `guard_total=2277`, `guard_invoked=1127`, `guard_orphaned=1123`, `guard_optout_listed=554`, `guard_unwired_baselined=551`, `guard_unwired_new=18`, `guard_optout_duplicate=0`, `guard_optout_claim_unbacked=0`, `dead_dispatch_arms=0`, `installed_hooks=2`, `installed_hooks_not_canonical=0`, `guard_wiring_ok=false`).
  - 18 new unwired guards: `check-freebsd-pkg-staging.shs`, `check-release-pr-runner-isolation.shs`, `check-simpleos-arm64-el0-fsync.shs`, `check-simpleos-arm64-el1-permissions.shs`, `check-simpleos-arm64-fat32-preopen.shs`, `check-simpleos-arm64-fat32-reject.shs`, `check-simpleos-arm64-fd-flags.shs`, `check-simpleos-arm64-gpu-scanout.shs`, `check-simpleos-arm64-load-segments.shs`, `check-simpleos-arm64-mmap-exhaustion.shs`, `check-simpleos-arm64-ram-fd.shs`, `check-spipe-artifact-ledger.shs`, `check-watchdog-proc-stat-detached-zombie.shs`, `merge-group-trusted-tier-test.shs`, `pr-trusted-candidate-tier-test.shs`, `replay-dynload-exact-lifecycle.shs`, `rv32-nvme-fw-in-loop-receipt-test.shs`, `test-windows-p4-link-capture.shs`.
- `sh scripts/check/check-vulkan-provider-archive-retention.shs`: `PASS` (`rc=0`, `retained_provider_available=73`).
- `sh scripts/check/riscv-fpga-preflight-common.shs --self-test`: `PASS` (`rc=0`, `RISCV_FPGA_PREFLIGHT_COMMON_SELF_TEST: PASS`).
- `sh test/01_unit/scripts/guard_optout_wave4_batch_test.shs`: `FAIL` (`rc=1`, `30/31` pass; `llm_caret_claude_cli_trace_passes` rc=1: `71` files / `70` mapped, `1570` symbols / `1525` traced).
- `sh test/01_unit/scripts/guard_optout_fail_closed_test.shs`: `FAIL` (`rc=1`, `16/17` pass; `nvme_firmware_selftest_passes` rc=1: `STATUS: FAIL cosmos-package-boot: SIMPLE_BINARY must name an admitted deployed Stage-4 compiler`).
- New blockers added: `blk_s4_18_new_unwired_20261222`, `blk_s4_llm_caret_trace_20261222`, `blk_s4_nvme_stage4_selftest_20261222`.

### 2. `system_cover_gate_reports_791_legacy_feature_specs_as_failures_2026-08-04`

- `SIMPLE_LIB=src <tip-seed> test test/01_unit/app/test_runner_new/cover_admission_spec.spl --mode=interpreter --no-cache --no-db --no-session-daemon`: `PASS` (`11/11`, `rc=0`).
- `SIMPLE_LIB=src <tip-seed> test test/01_unit/app/test_runner_new/cover_admission_preservation_spec.spl --mode=interpreter --no-cache --no-db --no-session-daemon`: `PASS` (`3/3`, `rc=0`).
- `SIMPLE_BIN=<tip-seed> SIMPLE_LIB=src sh scripts/check/check-test-runner-cover-admission.shs --root <worktree>`: `PASS` (`6 coverage-admission policy cases checked`, `rc=0`).
- Stage-3 `simple-p3` binary unavailable on this lane; `crit_cover_gate_stage3` (`not_run` receipt `rcpt_s4_stage3_notrun_20261222`) and `blk_p2w4_b7_stage3_cover` (TODO 1294) remain open.

### 3. `class_field_array_dict_bracket_reads_native_unsafe_2026-11-06`

- `sh scripts/check/check-class-field-dict-bracket-read.shs`: `FAIL` (`rc=1`, `358 class-field array-dict bracket read(s) across 183 field(s), baseline 237: use .get(k) ?? [] (run --list)`).
- `SIMPLE_LIB=src <tip-seed> test test/01_unit/compiler/50.mir/class_field_array_dict_index_read_spec.spl --mode=interpreter --no-cache --no-db --no-session-daemon`: `PASS` (`7/7`, `rc=0`).
- `SIMPLE_LIB=src <tip-seed> run test/fixtures/compiler/class_field_array_dict/main.spl` (interpreter only, NOT native proof): `PASS` (`CLASS_FIELD_ARRAY_DICT_PASS|checks=21`, `rc=0`).
- Added explicit `bug_acceptance`, non-vacuous `bug_scope_selectors` (`seed_interp`, `ratchet_shell`, `native_build`), fresh `bug_acceptance_receipts`, and `bug_blockers` (`blk_s4_ratchet_358_gt_237`, `blk_s4_native_fixture_pending`).

### 4. `draw_ir_producer_allocation_counter_selfhost_gap_2026-07-31`

- Source inspection (`grep -rn WidgetDrawIrStorage src/ test/05_perf/graphics_2d/draw_ir_producer_storage_receipt_spec.spl`): `WidgetDrawIrStorage` is absent from `src/` and referenced only in `test/05_perf/graphics_2d/draw_ir_producer_storage_receipt_spec.spl` lines `14, 36, 48, 62`.
- `SIMPLE_LIB=src <tip-seed> test test/01_unit/runtime/heap_collection_counters_facade_spec.spl --mode=interpreter --no-cache --no-db --no-session-daemon`: `FAIL` (`0/1`, `rc=1`, `expected 257 to be greater than 257` / `expected 0 to be greater than 0`; expected under seed interpreter because seed values do not use the core-C heap registry).
- Added non-vacuous `bug_scope_selectors` matching `stage2_native_build` (`execution=native_build`, `backend=self_hosted_stage2`, `stage=stage2`, `host_os=linux`, `host_arch=aarch64`) while preserving prior Stage-2 receipts and `blk_draw_ir_receipt_hir_lowering`. The `WidgetDrawIrStorage` grep check and seed-interpreter `heap_collection_counters_facade_spec.spl` observation are kept in `bug_investigation_logs` only (not as required closure criteria or cross-route receipts).

## Shard Table-Shape Verification

- `guard_wiring_optout_false_exemptions_2026-08-06.sdn`: `PASS — 57 row(s) checked across 11 table(s), 0 malformed (0 baselined)`
- `system_cover_gate_reports_791_legacy_feature_specs_as_failures_2026-08-04.sdn`: `PASS — 34 row(s) checked across 11 table(s), 0 malformed (0 baselined)`
- `class_field_array_dict_bracket_reads_native_unsafe_2026-11-06.sdn`: `PASS — 30 row(s) checked across 10 table(s), 0 malformed (0 baselined)`
- `draw_ir_producer_allocation_counter_selfhost_gap_2026-07-31.sdn`: `PASS — 19 row(s) checked across 10 table(s), 0 malformed (0 baselined)`

## Canonical `unknown_reason` Check

All four shards keep canonical `unknown_reason: untriaged` in `bug_effort`. No bug transitioned to `closed`, and all historical trails were preserved intact.
