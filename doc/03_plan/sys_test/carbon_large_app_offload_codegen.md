# System Test Plan — Carbon Large-App Offload Codegen (`1,000+` Modules)

**Feature Slug:** `carbon_large_app_offload_codegen`  
**Date:** 2026-12-08  
**Feature Requirements:** [carbon_large_app_offload_codegen.md](../../02_requirements/feature/carbon_large_app_offload_codegen.md)  
**NFR Requirements:** [carbon_large_app_offload_codegen.md](../../02_requirements/nfr/carbon_large_app_offload_codegen.md)  
**Executable SPipe Spec Target:** `test/03_system/compiler/build_perf/carbon_large_app_offload_codegen_spec.spl`  
**Generated Manual Destination:** `doc/06_spec/03_system/compiler/build_perf/carbon_large_app_offload_codegen_spec.md`  
**Layout Guard:** NEVER place `*_spec.spl` under `doc/06_spec/` (`find doc/06_spec -name '*_spec.spl' | wc -l` must be `0`).

---

## 1. SPipe Built-In Matcher & Placeholder Contract

- **Allowed Matchers ONLY:** `to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`.
- **Fail-Fast Placeholder Contract:** Before a lane completes its implementation, any unimplemented setup or checker helper MUST fail explicitly via `assert(false)` or `fail("not implemented: <helper>")`. `pass_todo`, empty `it` blocks, and `expect(true).to_equal(true)` are strictly forbidden.
- **Manual-Facing `step("...")` Discipline:** Every scenario must use explicit `step("Given ...")` / `step("When ...")` / `step("Then ...")` calls so the generated Markdown manual in `doc/06_spec/03_system/compiler/build_perf/carbon_large_app_offload_codegen_spec.md` is self-explanatory without opening the `.spl` source.

---

## 2. Shared Setup, Action & Checker Helpers (Defined Before Sidecars/Implementation)

| Helper Name | Role | Contract / Fail-Fast Rule |
|---|---|---|
| `offload_setup_temp_workspace(prefix: text, module_count: i64) -> text` | Setup | Creates isolated temp workspace with `module_count` deterministic `.spl` units (pure, macro, `pc{...}` AOP, `__init__.spl`/nominal fallback mix); unimplemented stub MUST call `assert(false, "not implemented: offload_setup_temp_workspace")`. |
| `offload_setup_prebuilt_pack(root: text, pack_name: text, semver: text, triple: text, tier: text) -> text` | Setup | Builds/stages `.a` + invokes `sidecar_main.spl` to emit `PrebuiltSidecarV1`; unimplemented stub MUST call `assert(false, "not implemented: offload_setup_prebuilt_pack")`. |
| `offload_setup_enrolled_remote_host(root: text) -> text` | Setup | Generates Ed25519 keypair + `DistributedSignedGrantV2` + `BuildHostV1` harness config in temp directory; unimplemented stub MUST call `assert(false, "not implemented: offload_setup_enrolled_remote_host")`. |
| `offload_run_native_build(root: text, args: [text]) -> OffloadRunResultV1` | Action | Executes `native-build` with `SIMPLE_PHASE_PROFILE=1` and returns exit code, stdout/stderr, `unit_offload_receipt.sdn`, `linker_transport_plan.sdn`, and output binary SHA-256; unimplemented stub MUST call `assert(false, "not implemented: offload_run_native_build")`. |
| `offload_check_receipt_pure_ratio(receipt_sdn: text, min_pure_pct: i64)` | Checker | Parses `unit_offload_receipt.sdn`, asserts `pure_ordinary_offload_count * 100 / total_units >= min_pure_pct` with `to_be_greater_than` / `to_equal`; unimplemented stub MUST call `assert(false, "not implemented: offload_check_receipt_pure_ratio")`. |
| `offload_check_prebuilt_zero_codegen(receipt_sdn: text)` | Checker | Asserts `prebuilt_parsed == 0`, `prebuilt_typed == 0`, `prebuilt_lowered == 0`, `prebuilt_emitted == 0` using `to_equal(0)`; unimplemented stub MUST call `assert(false, "not implemented: offload_check_prebuilt_zero_codegen")`. |
| `offload_check_zero_copy_cas(receipt_sdn: text, plan_sdn: text)` | Checker | Asserts `payload_writes_on_hit == 0` and all `PinnedFileRange` paths resolve in `binary_object_cas`; unimplemented stub MUST call `assert(false, "not implemented: offload_check_zero_copy_cas")`. |
| `offload_check_output_parity(bin_a: text, bin_b: text)` | Checker | Asserts identical execution stdout and identical `file_hash_sha256_or_empty` (or deterministic section digest) with `to_equal`; unimplemented stub MUST call `assert(false, "not implemented: offload_check_output_parity")`. |

---

## 3. System Test Scenarios & Traceability

| Scenario ID | Requirements (`REQ` / `NFR`) | Manual `step("...")` Flow | Assertions (Built-In Matchers Only) |
|---|---|---|---|
| **SCN-OFFLOAD-001** | `REQ-OFFLOAD-001`, `NFR-OFFLOAD-005` | `step("Given a 128-module workspace built via --entry without --entry-closure")` -> `step("When native-build runs under default per-file unit pool")` -> `step("Then no two-pass HIR/MIR fallback occurs and binary SHA-256 matches --entry-closure")` | `expect(res_entry.exit_code).to_equal(0)`; `expect(res_entry.stdout).to_contain("[file-worker]")`; `expect(res_entry.stdout.contains("HIR pool skipped")).to_equal(false)`; `expect(res_entry.binary_sha256).to_equal(res_closure.binary_sha256)` |
| **SCN-OFFLOAD-002** | `REQ-OFFLOAD-002`, `REQ-OFFLOAD-003`, `NFR-OFFLOAD-004` | `step("Given a mixed workspace with pure modules, macro definitions, on pc{...} advice, and __init__.spl nominal fallback")` -> `step("When UnitOffloadClassifierV1 partitions the UnitInventoryManifestV1 without reading .rr as a forward key input")` -> `step("Then pure modules route to PURE_ORDINARY_OFFLOAD with import_hir_lowered=0 while macro, AOP, and fallback units stay local")` | `expect(pure_unit.offload_class).to_equal("PURE_ORDINARY_OFFLOAD")`; `expect(macro_unit.offload_class).to_equal("MACRO_BARRIER_LOCAL")`; `expect(aop_unit.offload_class).to_equal("AOP_WEAVE_LOCAL")`; `expect(fallback_unit.offload_class).to_equal("TLDR_FALLBACK_LOCAL")`; `expect(receipt.import_hir_lowered).to_equal(0)`; `expect(classifier_stats.rr_forward_reads).to_equal(0)` |
| **SCN-OFFLOAD-003** | `REQ-OFFLOAD-004`, `NFR-OFFLOAD-005`, `NFR-OFFLOAD-007` | `step("Given an enrolled BuildRunner host with Ed25519 authority keys and CAS store")` -> `step("When PURE_ORDINARY_OFFLOAD units execute remotely and return RemoteCompletionEnvelopeV1")` -> `step("Then valid signatures populate ObjectHandoffQueueV1 with payload_writes_on_hit=0 and tampered signatures fall back fail-closed locally")` | `expect(verified_count).to_be_greater_than(0)`; `expect(receipt.payload_writes_on_hit).to_equal(0)`; `expect(tamper_res.remote_local_fallback_count).to_be_greater_than(0)`; `expect(tamper_res.binary_sha256).to_equal(baseline.binary_sha256)` |
| **SCN-OFFLOAD-004** | `REQ-OFFLOAD-006`, `NFR-OFFLOAD-004` | `step("Given two distinct consumer apps linking Carbon packs emitted by sidecar_main.spl")` -> `step("When pack sidecars are validated with std_archive_admit_strict_v1 and prebuilt_admit_archive_v1")` -> `step("Then placeholder 'unknown' is refused and valid packs link with parsed=0, typed=0, lowered=0, emitted=0")` | `expect(bad_admit.ok).to_equal(false)`; `expect(bad_admit.refusal).to_start_with("std-archive-refused:")`; `expect(good_admit.ok).to_equal(true)`; `expect(receipt.prebuilt_parsed).to_equal(0)`; `expect(receipt.prebuilt_emitted).to_equal(0)` |
| **SCN-OFFLOAD-005** | `REQ-OFFLOAD-001`..`005`, `NFR-OFFLOAD-001`..`004`, `NFR-OFFLOAD-006` | `step("Given a 1,024-module generated multi-package app with 90%+ pure modules")` -> `step("When cold, 0-dirty warm, and 1-dirty incremental builds execute")` -> `step("Then 0-dirty <=25ms, 1-dirty <=250ms, pure ratio >=90%, coord RSS <=256MiB, worker RSS <=1.2GiB, and unattributed phases <=5%")` | `expect(cold_receipt.total_units).to_be_greater_than(999)`; `expect(pure_pct).to_be_greater_than(89)`; `expect(warm_receipt.warm_startup_ms).to_be_less_than(26)`; `expect(one_dirty_receipt.one_dirty_inline_ms).to_be_less_than(251)`; `expect(cold_receipt.coord_peak_rss_kib).to_be_less_than(262145)`; `expect(cold_receipt.unattributed_phase_bps).to_be_less_than(501)` |
| **SCN-OFFLOAD-006** | `REQ-OFFLOAD-005`, `NFR-OFFLOAD-005`, `NFR-OFFLOAD-007` | `step("Given out-of-order completion of local and remote .o descriptors plus prebuilt .a archives")` -> `step("When object_handoff_link_bridge_v1 builds LinkerTransportPlanV1")` -> `step("Then logical_position order is strictly monotonic, window_live_bytes_after_index=0, and output matches serial baseline")` | `expect(plan.ok).to_equal(true)`; `expect(plan.inputs_ordered).to_equal(true)`; `expect(plan.window_live_bytes_after_index).to_equal(0)`; `expect(offload_bin_sha).to_equal(serial_bin_sha)` |

---

## 4. Mandatory Companion Gates

1. `sh scripts/audit/direct-env-runtime-guard.shs --working`
2. `sh scripts/build/build-carbon-libs.shs --check-versions`
3. `SIMPLE_LIB=src bin/simple test test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl --mode=interpreter`
4. `find doc/06_spec -name '*_spec.spl' | wc -l` -> `0`
