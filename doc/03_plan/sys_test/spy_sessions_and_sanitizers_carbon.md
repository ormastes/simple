# System Test Plan — Spy Sessions & LLVM-Independent Sanitizers (Carbon)

**Date:** 2026-12-11 (KST)
**Audited & Synchronized Base:** `origin/release/1.0.0` at `b3e6a1b885d43faa73739e3d22269f8e115f39ee`
**Feature Requirements:** [spy_sessions_and_sanitizers_carbon.md](../../02_requirements/feature/spy_sessions_and_sanitizers_carbon.md) (`REQ-SPY-001..017`, `REQ-SAN-001..030`, `REQ-JNT-001..002`)
**Detail Design v1:** [spy_sessions_and_sanitizers_carbon_design_2026-12-11.md](../../05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md)

---

## 1. Test Rules & Pre-Locked Shared Helpers

- **Executable Specs Location:** All `.spl` tests reside strictly under `test/`. Generated/manual `.md` specs reside under `doc/06_spec/` (`find doc/06_spec -name '*_spec.spl' | wc -l` MUST stay `0`).
- **Built-in Matchers Only:** `to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`.
- **SPipe Docgen Annotations (`PR #15958`):** Primary scenario specs use `# @manual_section`, `# @help_topic`, `# @interface`, and `# @targets` so `spipe_docgen` generates readable user manuals without needing to inspect source `.spl`.
- **Pre-Locked Shared Interfaces & Fail-Fast Placeholders:** Before sidecars generate fixtures or test skeletons, the primary owner defines:
  - Flow helpers: `step_spy_launch_checked(...)`, `step_spy_attach_live(...)`, `step_spy_verify_finding(...)`, `step_spy_verify_verdict(...)`, `step_pool_reuse_control(...)`, `step_pool_reuse_stale(...)`.
  - Placeholder contract: unimplemented test helpers call `assert(false)` with a descriptive unimplemented message (`fail("TODO: WP-XX pending")`), never silent `expect(true).to_equal(true)` or `pass_todo`.

---

## 2. Complete Requirement-to-Test Coverage Matrix

### 2.1 Track 0 — Shared Spy Contract (`REQ-SPY-001`–`REQ-SPY-017`)

| Requirement | Scenario ID | Target Spec Path | Evidence Type |
|---|---|---|---|
| `REQ-SPY-001` | `SPY-01` | `test/01_unit/lib/trace/observer_v1_compat_spec.spl` | `protocol` (archived 96B V1 golden byte identity + `--mem` join) |
| `REQ-SPY-002` | `SPY-02` | `test/03_system/app/spy/feature/spy_erased_build_spec.spl` | `exec` + `binary` (dual compile hash parity + `InstrumentationAbsent`) |
| `REQ-SPY-003` | `SPY-03` | `test/01_unit/lib/trace/spy_site_identity_spec.spl` | `api` (2 modules x 2 inlines + stale manifest refusal) |
| `REQ-SPY-004` | `SPY-04` | `test/03_system/app/spy/feature/spy_launch_attach_spec.spl` | `exec` (suspended frame gen + pre-attach unknown history) |
| `REQ-SPY-005` | `SPY-05` | `test/01_unit/lib/trace/spy_control_cas_spec.spl` | `protocol` (2-writer epoch race + retry + failed prepare rollback) |
| `REQ-SPY-006` | `SPY-06` | `test/02_integration/compiler/loader/spy_hotswap_pin_spec.spl` | `api` (8-slot pin capacity + `SMF-E-HOTSWAP-FULL` + unwind reclaim) |
| `REQ-SPY-007` | `SPY-07` | `test/01_unit/lib/trace/spy_bounded_resources_spec.spl` | `protocol` (4,097 sites -> `ResourceExhausted` + sticky finding on ring full) |
| `REQ-SPY-008` | `SPY-08` | `test/02_integration/app/spy/spy_recovery_torn_tail_spec.spl` | `binary` (double stop, `TimedOut` drain, mid-record `IncompleteTail`) |
| `REQ-SPY-009` | `SPY-09` | `test/03_system/app/spy/feature/spy_scope_honesty_spec.spl` | `exec` (alloc vs unobserved FFI vs absent GPU provider) |
| `REQ-SPY-010` | `SPY-10` | `test/03_system/app/spy/feature/spy_preattach_history_spec.spl` | `exec` (mid-run MSan/TSan attach discloses unknown pre-attach history) |
| `REQ-SPY-011` | `SPY-11` | `test/03_system/app/spy/feature/spy_codegen_provenance_spec.spl` | `exec` (inlining, recursion, retired module late event mapping) |
| `REQ-SPY-012` | `SPY-12` | `test/05_perf/app/spy/spy_llvm_free_cost_spec.spl` | `artifact` (no-LLVM dep manifest + 30+ AB/BA paired bootstrap CI) |
| `REQ-SPY-013` | `SPY-13` | `test/03_system/app/spy/feature/spy_shared_profile_cli_spec.spl` | `exec` (CLI & API parity + analysis-only has `runtime_epoch: null`) |
| `REQ-SPY-014` | `SPY-14` | `test/01_unit/lib/trace/sanitizer_profile_strict_spec.spl` | `protocol` (schema major, duplicate ext, mixed `trace:`/`sanitizer:`, 0 loads) |
| `REQ-SPY-015` | `SPY-15` | `test/02_integration/app/spy/spy_commit_retry_spec.spl` | `protocol` (`(request_id, request_sha256)` recovery vs modified-profile refusal) |
| `REQ-SPY-016` | `SPY-16` | `test/02_integration/app/spy/spy_witness_provenance_spec.spl` | `protocol` (cross-process witness join, clock reorder non-causality, bad map reject) |
| `REQ-SPY-017` | `SPY-17` | `test/03_system/app/spy/feature/spy_verdict_dimensions_spec.spl` | `exec` + `text` (all 6 verdict cases identical across CLI/SDN/JSON/TUI) |

### 2.2 Track 1 — Sanitizers (`REQ-SAN-001`–`REQ-SAN-030`) & Joint Demos (`REQ-JNT-001`–`REQ-JNT-002`)

| Requirements | Scenarios | Target Spec Path(s) |
|---|---|---|
| `REQ-SAN-001`, `009`, `030` | `S01`, `S09`, `S30` | `test/01_unit/lib/sanitizer/sanitizer_facade_lease_spec.spl` (replaces/extends string-only `sanitizer_spec.spl` with executable semantics, lease refcount, hook reentrancy, drain timeout) |
| `REQ-SAN-002`, `REQ-JNT-001` | `S02`, Joint 1 | `test/03_system/app/spy/feature/spy_pool_generation_pilot_spec.spl` (single-slot pool `gen=1/17 -> gen=2/41`, zero physical read on stale `A`, `41` on valid `B`) |
| `REQ-SAN-003`, `004`, `025` | `S03`, `S04`, `S25` | `test/01_unit/lib/sanitizer/asan_extent_lifecycle_spec.spl` (exact-integer oracle, zero-length, `realloc`, arena reset, slot rollover, reader pin quiescence) |
| `REQ-SAN-005` | `S05` | `test/01_unit/lib/rt_base/checked_ops_arith_spec.spl` (`CHECKED_I64_MIN/-1`, `/0`, `shl` range + `a << shift`, no host UB) |
| `REQ-SAN-006`, `028` | `S06`, `S28` | `test/02_integration/compiler/interp/spy_interp_selective_execir_spec.spl` (multi-epoch re-enable + per-function `ExecIR` vs `CheckedTreeWalk`) |
| `REQ-SAN-007`, `REQ-JNT-002` | `S07`, Joint 2 | `test/03_system/app/spy/feature/spy_masked_gather_matrix_spec.spl` (4-element `[0,1,2,4]` x 16 masks: 8 fail lane 3, 8 pass + passthrough) |
| `REQ-SAN-008`, `021` | `S08`, `S21` | `test/02_integration/app/spy/spy_quota_and_1000_soak_spec.spl` (separate report vs shadow exhaustion + 1,000-session RSS/lease steady state) |
| `REQ-SAN-010`, `011`, `013` | `S10`, `S11`, `S13` | `test/03_system/app/spy/feature/spy_native_parity_and_switch_spec.spl` (x86-64 parity, live frame variant switch, dead-result checked op preservation) |
| `REQ-SAN-012`, `026` | `S12`, `S26` | `test/01_unit/lib/sanitizer/msan_two_plane_and_ffi_spec.spl` (4 KiB 2-plane leaves, `memmove` both directions, short-read vs negative FFI error) |
| `REQ-SAN-014` | `S14` | `test/01_unit/lib/sanitizer/msan_partial_init_spec.spl` (4B partial init, branch on undef vs masked control) |
| `REQ-SAN-015`, `016`, `027` | `S15`, `S16`, `S27` | `test/01_unit/lib/sanitizer/tsan_fasttrack_oracle_spec.spl` (3-task reader vector upgrade, task migration, release/acquire tokens vs relaxed flag) |
| `REQ-SAN-017`, `029` | `S17`, `S29` | `test/01_unit/lib/sanitizer/lsan_checkpoint_reachability_spec.spl` (checkpoint delta, root scan, queue overflow/missing root downgrade) |
| `REQ-SAN-018` | `S18` | `test/03_system/app/spy/feature/spy_gpu_fence_and_lanes_spec.spl` (multi-stream fences, premature buffer recycle, convergent lanes, missing adapter -> unsupported) |
| `REQ-SAN-019`, `020` | `S19`, `S20` | `test/05_perf/app/spy/spy_sanitizer_workload_matrix_spec.spl` (LLVM-free `SIMPLE_STRICT_INTERP=1` closure + AB/BA perf matrix) |
| `REQ-SAN-022`, `023`, `024` | `S22`, `S23`, `S24` | `test/01_unit/compiler/frontend/sanitize_attribute_tag_spec.spl` (`@sanitize`, `@no_sanitize`, `SPL-TAG-001`, SSpec/SHS launch vs attach) |


### 2.3 Track 2 — Dynloadable SKLEE Scenarios (`SK-01`–`SK-24`) & Track 3 — Codegen Scenarios (`CG01`–`CG24`)

| Requirements | Scenarios | Target Spec Path |
|---|---|---|
| `REQ-SKL-001`, `002`, `003` | `SK-01`..`SK-05`, `SK-08`, `SK-11`, `SK-14`, `SK-17`..`SK-23` | `test/01_unit/lib/trace/sklee_scalar_and_profile_spec.spl` (`simple.spy/sklee-v1`, `bucket_boundary`, `QF_BV` SMT2, hash collision guard, 256-input equivalence, budget exhaustion & COW forks) |
| `REQ-SKL-004`, `005`, `006` | `SK-06`, `SK-07`, `SK-09`, `SK-10`, `SK-12`, `SK-13`, `SK-15`, `SK-16`, `SK-24` | `test/02_integration/app/spy/sklee_dynload_pool_and_replay_spec.spl` (lazy `simple_spy_analysis_plugin_v1` dynload, pool handle reuse, byte/aliasing, FFI, atomic `SKLW` crash recovery & replay classification) |
| `REQ-CGN-001`, `002`, `003` | `CG01`..`CG06`, `CG09`, `CG15`..`CG18`, `CG24` | `test/01_unit/compiler/backend/highly_dynloadable_codegen_policy_spec.spl` (host-default static vs dynloadable codegen residency, `compile_native_stub` refusal, edge cycles, SysV ABI, epoch-invariant cache keys) |
| `REQ-CGN-004`, `005`, `006` | `CG07`, `CG08`, `CG10`..`CG14`, `CG19`..`CG23` | `test/02_integration/compiler/backend/checked_native_simd_and_gpu_kernel_spec.spl` (`MachFunction` verifier, 2-stage `[start, end)` PC map, masked `u32` SIMD, odd+1 GPU kernel `[99,2,0,99,6]` & `513`-group residency/cancel pin) |
