# Local Research — Spy Sessions & LLVM-Independent Sanitizers (Carbon Audit)

**Date:** 2026-12-11 (KST)
**Audited & Synchronized Base:** `origin/release/1.0.0` at `b3e6a1b885d43faa73739e3d22269f8e115f39ee` (covering pinned baseline `f1b186e19b00926296f5219d96c304495b2c8d06` plus PRs #15945–#15960)
**Companion Reports:** [0. Shared Spy Contract](../../03_plan/release/1.0.0/simple_00_spy_contract.md) · [1. LLVM-Independent Sanitizers](../../03_plan/release/1.0.0/simple_01_spy_sanitizers.md)

---

## 1. Observer, Trace & Spy CLI Infrastructure (`src/lib/common/trace/`, `src/lib/nogc_sync_mut/trace/`, `src/app/spy/`)

| Module / Path | Carbon Pack / Unit | Observed Implementation Facts | Carbon Design Impact |
|---|---|---|---|
| `src/lib/common/trace/observer_contract_v1.spl` | `simple_common` / `std-diagnostics` | `TRACE_OBSERVER_SCHEMA_V1 = 1`, `TRACE_OBSERVER_EVENT_BYTES_V1 = 96`. `TraceFailureV1` has 11 variants (`UnsupportedTarget=1 .. InvalidHandle=11`). `TraceEventKindV1` has 10 tags (`1..10`). `TracePreparedV1(slot, incarnation)`, `TraceSessionV1(slot, incarnation, generation)`, `TraceSiteV1(module_instance: u64, site_id: u32)`. `TraceObserverV1` specifies idempotent `request_stop`, `TimedOut` drain retaining `Draining`, and `release` never unloading provider code. | Preserve V1 96-byte wire format and event tags untouched. Add companion session, manifest, receipt, finding, and 3D verdict contracts inside `std-diagnostics`. |
| `src/lib/common/trace/observer_event_codec_v1.spl` | `simple_common` / `std-diagnostics` | `trace_event_encode_v1` / `trace_event_decode_v1` enforce exact 96-byte LE layout (`version=1`, `size=96`, `reserved_zero=0`). `trace_event_decode_words_v1` decodes 12 `u64` words without `[u8]` allocation (`@allow(primitive_api)`). | Keep cold-path and zero-alloc word decoding intact; reference raw-edge sequences/contexts from the new length-framed findings stream (`*.spy.evd`). |
| `src/lib/common/trace/observer_site_plan_map_v1.spl` | `simple_common` / `std-diagnostics` | `SITE_PLAN_MAP_MAX_SITES_V1 = 4096`. `SiteCaptureModeV1` (`ERASED`, `DYNAMIC_READY`, `STATIC_ON`). `SitePlanMapV1` enforces `expected_epoch` (`InvalidHandle`), `ResourceExhausted` at 4,096 sites, and deterministic sorted SDN export (`site_plan_map_to_sdn`). | Keep control-plane map lookup out of per-access hot paths; surface capacity exhaustion on >4,096 sites with no silent truncation; page inspection listings independently of activation. |
| `src/lib/common/trace/observer_config_v1.spl` | `simple_common` / `std-diagnostics` | Uses `sdn_parse_strict_v1` (`max_source_bytes: 4096, max_depth: 4, max_nodes: 64`) and requires sole `trace` root. **Live defect at line 138:** `if root.len() != 1` uses `Dict.len()`, which returns `-1` under Stage-2 native codegen (`CID-C3`). | Fix `root.keys().len()` at line 138 during implementation; model `simple.sanitizer/profile-v1` and `simple.sklee/profile-v1` as independent strict decoders using `d.keys().len()` and zero provider-load side effects. |
| `src/lib/common/trace/observer_aspect_config_v1.spl` | `simple_common` / `std-diagnostics` | `trace_aspect_config_v1` decodes `ASPECT_TRACE_OBSERVER_EXT_V1 = "simple.trace/observer-v1"`, checks `ext_major == 1`, `TRACE_CONFIG_SCHEMA_HASH_V1`, duplicate extensions, UTF-8 validity, and `4096` byte max. | Mirror the exact `ParamExt` intake pattern (`ASPECT_SANITIZER_PROFILE_EXT_V1`, `ASPECT_SKLEE_PROFILE_EXT_V1`) in `aspect_params.spl` without adding field ordinals. |
| `src/lib/common/trace/observer_resident_admission_v1.spl` | `simple_common` / `std-diagnostics` | `trace_resident_capabilities_v1()` returns `TraceBackendV1.None`, `"unqualified"`; `trace_resident_require_qualified_v1()` fails closed with `UnsupportedProfile`. | Preserve refusal for every unqualified target/provider pair; qualify producers via executable receipt verification before admission. |
| `src/lib/common/trace/observer_profile_v1.spl` & `src/app/spy/main.spl` | `simple_common` / `std-diagnostics` & `app-test` | `spy_profile_report_v2` folds V1 streams via `trace_profile_fold_v1` / `TraceProfileV2` with explicit `discontinuities`, `unmatched_exits`, `open_entries`, saturating `_sat_add_u64`, and `--mem <snapshot> [--run <id>]` join via `app.spy.mem_view`. | Keep `simple spy profile` output and exit code contracts intact; add `capabilities`, `enable`, `status`, `disable`, `findings`, and `sklee run|status|cancel|replay` inside `src/app/spy/`. |
| `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl` | `simple_nogc_sync_mut` / `std-diagnostics` | `XraySpyV1` wraps `XrayBackendV1` (Linux/Windows/Darwin/BSD) and `XrayLlvmAdapterV1`, enforces monotonic per-context sequence in `ingest()`, and sums `Loss` `payload0` + channel loss in `lost()`. | Extend Spy session coordination cleanly without locking the hot lockless channel CAS. |

---

## 2. Compiler Driver, Loader, Debug Broker & Interpreter Anchors

| Module / Path | Carbon Pack / Unit | Observed Implementation Facts | Carbon Design Impact |
|---|---|---|---|
| `src/compiler/80.driver/driver_xray_policy.spl` | `compiler_driver` / `c-driver` | Separates static `--xray` / `--spy=off\|balanced\|full_functions` from runtime `AspectParamsV1`. `XRAY_NEVER_MODULE_PREFIXES` currently excludes `common.trace.`, `nogc_sync_mut.trace.`, and `*.allocator`. `driver_target_trace_capability_v1` fails closed (`Unavailable`). | Add `nogc_async_mut.sanitizer.`, `nogc_sync_mut.sanitizer.`, `gc_sync_mut.sanitizer.`, `gc_async_mut.sanitizer.`, and `common.rt_base.checked_ops*` to `XRAY_NEVER_MODULE_PREFIXES` to prevent infinite recursive instrumentation. |
| `src/compiler/99.loader/joinpoint_slots.spl` | `compiler_driver` / `c-loader` | Page-aligned RW-only data table (`protection_transitions == 0`, never RX). Uses `rt_par_atomic_xchg_i64` / `rt_par_atomic_load_i64`, `pin_reader()`/`unpin_reader()`, and retains `RetiredTarget` until `drain_retired()` sees `reader_pins == 0`. | Reuse as the prepared native dispatch boundary for checked vs unchecked entry variants; never rewrite executable instruction streams. |
| `src/compiler/99.loader/hot_swap_pin.spl` | `compiler_driver` / `c-loader` | 8-slot (`HOT_SWAP_CAPACITY = 8`) lockless `HotSwapSlot` with `AtomicI64` CAS generation commit, `hot_swap_read_begin`/`hot_swap_read_end` reader refcounts, `hot_swap_reclaim`, and `hot_swap_rollback`. | Carry `HotSwapRead` generation pins across fiber suspension/resume; surface `SMF-E-HOTSWAP-FULL` backpressure explicitly when all 8 slots remain pinned. |
| `src/app/cli_debug/debug_broker_adapter_v1.spl` & `output_journal_v1.spl` | `app-dap` | `DebugServiceBackendV1` tracks `<daemon>/<sid>` `QualifiedSessionId`, separates trusted `ASSERT_CHANNEL_ENV` side-channel halts from unverified stderr `ASSERT-RECORD` fallbacks, and streams stdout/stderr via `OutputJournalV1` (`next_seq`, `dropped_bytes`, `sink_rotations`). | **Important unit graph finding:** `app-test` (`src/app/spy`) does **not** depend on `app-dap`. Share pure session/control request & receipt contracts in `std-diagnostics`, and exchange control/evidence through `<root>/<daemon>/<sid>/spy/` without creating an `app-test <-> app-dap` edge. |
| `src/compiler/95.interp/mir_interpreter.spl` | `compiler_interp` / `c-interp` | Line 207 reads `SIMPLE_STRICT_INTERP=1` once into `strict_mode`. Lines 574–584 check unset `Copy`/`Move` locals. Lines 870 & 1215–1240 check `CheckedBinOp` i64 `Add`/`Sub`/`Mul`. **Line 1900** disables `ExecIR` globally (`if self.execir_enabled and not self.strict_mode`). | Replace global `ExecIR` kill-switch with per-function/per-entry `SpyInterpPlanSnapshotV1` so unselected functions keep `ExecIR` speed while selected functions execute checked MIR dispatch (`S28`). |

---

## 3. Sanitizer Libraries & Semantic Library Unit Graph Audit

### 3.1 Existing Defects in `src/lib/{nogc_async_mut,nogc_sync_mut}/sanitizer/` & `mem_tracker/`

Inspection of `release/1.0.0` confirms seven concrete implementation gaps that must be resolved before wiring automatic Spy-controlled sanitizers:

1. **Reverse Carbon Pack Dependency (`simple_nogc_async_mut -> simple_nogc_sync_mut`):**
   - `config/build/carbon_lib_packs.sdn` declares `simple_nogc_async_mut` depends ONLY on `simple_common+simple_nogc_async_immut`, whereas `simple_nogc_sync_mut` depends on `simple_common+simple_nogc_sync_immut+simple_nogc_async_mut`.
   - Yet `src/lib/nogc_async_mut/sanitizer/*/mod.spl` and `src/lib/nogc_async_mut/mem_tracker/mod.spl` currently `export use nogc_sync_mut...` — a backward edge against the pack DAG.
2. **Incomplete `san_enable_all` / `san_disable_all` & Empty Re-Exports (`nogc_async_mut/sanitizer/mod.spl`):**
   - Lines 32–42 call `{asan,ubsan,tsan,msan}_{enable,disable}` and omit `lsan_enable`/`lsan_disable`, while `san_report_all()`/`san_reset_all()`/`san_total_errors()` (lines 44–59) include LSan.
   - Lines 61–94 contain empty `# Re-exports:` comment sections with no `export` statements.
3. **UBSan `UBSAN_MIN_I64` Off-by-One (`nogc_sync_mut/sanitizer/ubsan/mod.spl:21`):**
   - `val UBSAN_MIN_I64: i64 = -9223372036854775807` misses `-9223372036854775808` (`I64_MIN`).
4. **UBSan Missing `I64_MIN / -1` Check (`ubsan/mod.spl:99-107`):**
   - `ubsan_div_i64` only checks `b == 0`; `(-9223372036854775807 - 1) / -1` triggers host `SIGFPE` / UB.
5. **UBSan `ubsan_shl_i64` Wrong Return Value (`ubsan/mod.spl:112-120`):**
   - Returns `a` instead of `a << shift` on a valid shift `0 <= shift < 64`.
6. **UBSan Post-Event Host UB (`ubsan/mod.spl:67,77,97`):**
   - `ubsan_add_i64`, `ubsan_sub_i64`, `ubsan_mul_i64` still evaluate `a + b`, `a - b`, `a * b` after recording an overflow event.
7. **ASan First-Match Linear Scan & Overflowing Bounds (`asan/mod.spl:47-53, 97-115`) + Unrefcounted LSan Global Toggle (`lsan/mod.spl:31-38`):**
   - `asan_find_index` stops at the first matching `id` (breaks reused pool/slot IDs across generations).
   - `offset + access_size > alloc_size` can overflow `i64` and accepts negative `access_size`.
   - `lsan_enable`/`lsan_disable` directly flip global `mem_enable()`/`mem_disable()`, breaking concurrent manual + Spy consumers (`S01`, `S09`, `S30`).

### 3.2 Semantic Library Unit Graph (`scripts/check/lib_unit_graph/`)

- `unit_map.txt` places `sanitizer`, `trace`, and `mem_tracker` in unit `diagnostics` (L24 in `unit_map.txt` tier order), and maps `file any runtime_ rt-base` / `dir any atom rt-base` in `rt-base` (L3).
- `compiler_app_unit_deps.txt` confirms `c-mir` and `c-loader` depend on `std-rt-base`, **not** `std-diagnostics`.
- Therefore, pure compiler-facing MIR semantic origin types and side-effect-free arithmetic/bounds predicates belong in `std-rt-base` (`src/lib/common/rt_base/` registered as `dir common rt_base rt-base` in `unit_map.txt`), while Spy session/profile/evidence contracts remain in `std-diagnostics` (`src/lib/common/trace/`).

---

## 4. Post-`f1b186e19b0` `release/1.0.0` Deltas Synchronized at `b3e6a1b885d4`

| PR / Commit | Landed Change | Carbon Alignment Requirement |
|---|---|---|
| **PR #15945** (`spy_mem_markers_need_binary_fd_append_2026-12-10.md`) | Added `rt_mem_trace_append_bytes(fd, ptr, len)` and `rt_mem_trace_append_array(fd, [u8])` with `O_EXCL \| O_NOFOLLOW` claim, EINTR retry, write-through flush, and **4,096-byte record cap**. | Write `*.spy.evd` binary finding frames through `rt_mem_trace_append_array` with strict `<= 4,032`-byte frame envelopes (`<= 4,000` B payload + 32 B frame header) so zero heap buffering or `\n` corruption occurs. |
| **PR #15949** (`db5c5aa69bf`) | Hardened `check-lib-unit-graph.shs` and `check-compiler-app-unit-graph.shs` (cross-family object collision guard, `..` path normalization, std target-list refusal). | Keep every new `.spl` file strictly inside its owning unit's DAG and `carbon_lib_packs.sdn` pack. |
| **PR #15952** (`20a198c6b1f`) | Shipped Carbon closed-domain bare attribute tags (`AttrTagDomainKind.Closed` + `SPL-TAG-001` EasyFix in `src/compiler/00.common/_Attributes/decl_attrs.spl`). | Register `@sanitize` and `@no_sanitize` in `AttrTagDomainKind.Closed` (`address`, `undefined`, `memory`, `thread`, `leak`), supporting bare `@sanitize(address, undefined)` canonically and legacy quoted `@sanitize("address", "undefined")` with `SPL-TAG-001` EasyFix. |
| **PR #15953 / #15959** | Closed compiler sync-IO ratchet (`compiler-sync-io-audit.shs`). | Keep `src/compiler/**` free of direct sync file I/O; file reads/writes of profiles, `*.spy.evd`, and `*.spy.idx.sdn` live in `src/app/spy/`, `src/app/cli_debug/`, or `nogc_sync_mut` owners. |
| **PR #15958** (`a0d1c3b8289`) | Landed Carbon CID (`std-structural`), `lossless_patch_v1.spl`, `# @manual_section` / `# @help_topic` / `# @interface` / `# @targets` docgen tags, 8-state `IFTR` traceability, and `help_surface_generated_data.spl` SHA-256 receipts. | Keep `simple spy` CLI dispatch isolated via `cli_run_file` (`CLI_MAIN_CLOSURE_CEILING = 1669` preserved), refresh `help_surface_generated_data.spl` when adding `simple spy` subcommands, and use `strict_v1` SDN + `d.keys().len()` everywhere. |
| **Existing DHR & C4 Plans** (`dhr_debug_spy_replay_recovery_plan_2026-11-17.md`, `sanitizer_matrix_plan.md`) | Established `BmSpyEmitter`, `FailureSlotV1`, `KpfRecoveryTransaction`, `portable_replay`, and C/Rust `sanitizer-matrix.shs`. | Reuse `XraySpyV1.ingest()` and DHR P2/P4 pin concepts; label `sanitizer-matrix.shs` strictly as `host_clang_sanitizer_oracle` complementary evidence, never as Simple runtime qualification. |


---

## 5. Track 2 (Dynloadable SKLEE) & Track 3 (Highly-Dynloadable Codegen) Code Audit (Appended 2026-12-11)

| Module / Path | Carbon Pack / Unit | Observed Implementation Facts | Carbon Design Impact |
|---|---|---|---|
| `src/compiler/50.mir/mir_contract.spl` & `src/compiler/00.common/_Attributes/layout_attrs.spl` | `compiler_mir`, `compiler_front` | `ContractContext` (`old_captures`, `return_value`), `LowererState`, and `BlockState` already model function contracts; `extract_text_arg` / `validate_attribute_tags` handle `@sanitize`/`@no_sanitize` closed domains. | Add optional `@sklee("bucket-small")` metadata parsing via `extract_text_arg` while keeping `SkleeStrictProfileV1` and all solver code out of ordinary compiler closure (`SK-18`, `SK-19`). |
| `src/compiler/00.common/backend_plugin/{model,receipt}.spl` | `compiler_front` / `c-common` | `BackendPluginRequestV1`, `BackendCapability` (`JitExecute..GpuEmit`), `BackendCapabilityAttestationV2`, and `BackendProviderReceipt` already enforce fail-closed descriptor attestation and `dynamic-bridge-projected-v1` separation. | Anchor `CodegenLoadResidencyV1` policy checks directly on `BackendPluginRequestV1` and `BackendProviderReceipt` without altering existing public struct layouts. |
| `src/compiler/70.backend/backend_plugin/{loader,registry,dynamic_loader,dynamic_adapter}.spl` | `compiler_codegen` / `c-backend` | `dynamic_loader.spl` stages `provider.dll` in `secure_temp_dir`, verifies pre/post SHA-256 `build_id`, resolves `simple_backend_plugin_v1` via `dynlib_symbol_address_v1`, and `dynamic_adapter.spl` verifies ELF/Mach-O/COFF object magic before noreplace publish. | Enforce `HostDefaultStaticResident` strictly for host-architecture default `native` ELF/Mach-O/COFF binary gen and route cross-ISA, GPU (`cuda`/`vulkan`/`opencl`/`hip`), source (`wasm`/`c`/`lua`/`vhdl`/`lean`/`byl`/`irtc`), and external IR backends via dynamic admission (`load_dynamic_backend_v1` / `load_backend_with_descriptor_v2`). |
| `src/compiler/70.backend/backend/native/{mod,mach_inst,regalloc,isel_x86_64,encode_x86_64,xray_sled_emit}.spl` | `compiler_codegen` / `c-backend` | `mod.spl` falls back to `compile_native_stub` on unknown targets; `mach_inst.spl` models `X86_XMM0..15` (`64..79`) and `X86_YMM0..15` (`96..111`); `regalloc.spl` implements `compute_live_intervals` with loop back-edge extension; `encode_x86_64.spl` produces real x86-64 `EncodedFunction` bytes. | Keep host-default x86-64 ELF emission statically resident, refuse `compile_native_stub` empty outputs via typed verification, add post-regalloc `MachVerifyResultV1`, and emit two-stage `[start, end)` PC provenance maps (`CG02`, `CG04`, `CG19`). |
