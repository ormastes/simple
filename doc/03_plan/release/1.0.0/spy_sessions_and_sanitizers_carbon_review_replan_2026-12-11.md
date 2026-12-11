# Carbon Review & Replan — Spy Sessions & LLVM-Independent Sanitizers (`release/1.0.0`)

**Date:** 2026-12-11 (KST)
**Audited & Synchronized Base:** `origin/release/1.0.0` at `b3e6a1b885d43faa73739e3d22269f8e115f39ee`
**Source Decision Reports:** [0. Shared Spy Contract](simple_00_spy_contract.md) · [1. LLVM-Independent Sanitizers](simple_01_spy_sanitizers.md) · [2. SKLEE](simple_02_sklee.md) · [3. Native Codegen](simple_03_native_codegen.md)
**Carbon Architecture v1:** [spy_sessions_and_sanitizers_carbon_v1.md](../../../04_architecture/spy_sessions_and_sanitizers_carbon_v1.md)
**Carbon Detail Design v1:** [spy_sessions_and_sanitizers_carbon_design_2026-12-11.md](../../../05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md)
**TUI / GUI Mockups:** [TUI Design](../../../05_design/spy_sessions_and_sanitizers_carbon_tui.md) · [GUI Design](../../../05_design/spy_sessions_and_sanitizers_carbon_gui.md)
**System Test Plan & Agent Tasks:** [System Test Plan](../../sys_test/spy_sessions_and_sanitizers_carbon.md) · [Agent Tasks](../../agent_tasks/spy_sessions_and_sanitizers_carbon.md)

---

## 1. Live `release/1.0.0` Carbon Zero-Duplication Ledger

| Plan Owner (Reports 0 & 1) | Live `release/1.0.0` Owner(s) | Carbon Pack (`carbon_lib_packs.sdn`) | `lib-split` Unit | Zero-Duplication Carbon Decision |
|---|---|---|---|---|
| **MIR Semantic Origin & Checked Predicates** | `src/compiler/50.mir/mir_instructions.spl`, new `src/lib/common/rt_base/{semantic_origin_v1,checked_ops_v1}.spl` | `simple_common` + `compiler_mir` | `std-rt-base` (L3) / `c-mir` | Put pure `SemanticOriginV1`, `MirCheckOpDescV1`, `BuildCheckManifestV1`, and overflow-safe predicates in `std-rt-base` (`c-mir` & `c-loader` already depend on `std-rt-base`, avoiding any `std-diagnostics` cycle). |
| **Observer Contract, Codec & Site Map** | `src/lib/common/trace/{observer_contract_v1,observer_event_codec_v1,observer_site_plan_map_v1,observer_profile_v1}.spl` | `simple_common` | `std-diagnostics` (L24) | Preserve V1 96-byte LE codec & 4,096-site map verbatim; add `spy_session_contract_v1.spl` and `spy_evidence_codec_v1.spl` beside them in `std-diagnostics`. |
| **Strict Config & Profile Extension Intake** | `src/lib/common/trace/{observer_config_v1,observer_aspect_config_v1}.spl`, `src/lib/common/plugin/aspect_params.spl` | `simple_common` | `std-diagnostics` / `std-rt-base` | Fix `root.len()` -> `root.keys().len()` at `observer_config_v1.spl:138`; add `simple.sanitizer/profile-v1` and `simple.sklee/profile-v1` via `AspectParamsV1.ext` + `sdn_parse_strict_v1`. |
| **Sanitizer Core & Memory Tracker Lease** | `src/lib/{nogc_async_mut,nogc_sync_mut,gc_async_mut,gc_sync_mut}/{sanitizer,mem_tracker}/` | `simple_nogc_async_mut` (core) + other 3 packs (facades) | `diagnostics` | **Invert backward edge:** move authoritative bounded shadow core + refcounted `TrackerConsumerLeaseV1` into `nogc_async_mut/{sanitizer,mem_tracker}`; make `nogc_sync_mut`/`gc_*` thin forwarding facades; repair ASan/UBSan/LSan defects in place. |
| **Checked MIR Interpreter** | `src/compiler/95.interp/mir_interpreter.spl` | `compiler_interp` | `c-interp` | Keep `SIMPLE_STRICT_INTERP=1` compatibility; replace global `ExecIR` kill-switch (`line 1900`) with per-entry `SpyInterpPlanSnapshotV1` + Spy finding hook so unselected functions keep `ExecIR`. |
| **Driver Policy & Attribute Registry** | `src/compiler/80.driver/driver_xray_policy.spl`, `src/compiler/00.common/_Attributes/{decl_attrs,attribute_schema_v1}.spl` | `compiler_driver` + `compiler_front` | `c-driver` / `c-common` | Register `@sanitize` & `@no_sanitize` under PR #15952 `AttrTagDomainKind.Closed` (`SPL-TAG-001` legacy string migration); exclude `*.sanitizer.*` and `common.rt_base.checked_ops*` in `XRAY_NEVER_MODULE_PREFIXES`. |
| **Loader Joinpoints & 8-Slot Pinning** | `src/compiler/99.loader/{joinpoint_slots,hot_swap_pin}.spl`, `src/lib/common/trace/observer_resident_admission_v1.spl` | `compiler_driver` + `simple_common` | `c-loader` / `std-diagnostics` | Reuse `JoinpointSlotTable` (RW data cells, `protection_transitions == 0`) + `HotSwapSlot` (`HOT_SWAP_CAPACITY = 8`, fiber pin carryover); keep `observer_resident_admission_v1` closed until executable receipt lands. |
| **Debug Broker & Output Journal** | `src/app/cli_debug/{debug_broker_adapter_v1,output_journal_v1}.spl` | App binary | `app-dap` | Broker exposes `<root>/<daemon>/<sid>/spy/{control.sdn,receipt.sdn,evidence.spy.evd,index.spy.idx.sdn}` via `std-diagnostics` contracts; preserves `output_journal_v1` separation from typed findings. |
| **Spy CLI & Evidence Views** | `src/app/spy/main.spl`, `src/app/cli/{_CliMain/main_and_help,command_registry,help_surface_generated_data}.spl` | App binary | `app-test` / `app-cli` | Keep `simple spy` routed via `cli_run_file("src/app/spy/main.spl", ...)` (`0` growth to `CLI_MAIN_CLOSURE_CEILING = 1669`); add `capabilities|enable|status|disable|findings|sklee`; refresh `help_surface_generated_data.spl`. |
| **Binary Append & Native Allocator Hooks** | `src/runtime/{runtime.c,runtime_native.c,runtime_alloc_observer.h}` (`PR #15945`) | C runtime | Runtime C | Write bounded `*.spy.evd` frames (`<= 4,032` B < `4,096` B cap) via `rt_mem_trace_append_array` on `O_EXCL \| O_NOFOLLOW` fd; keep `SIMPLE_ALLOC_OBSERVER_V1` zero-overhead when disabled. |
| **DHR & C4 Sanitizer Matrix Non-Duplication** | `doc/03_plan/app/debug/dhr_debug_spy_replay_recovery_plan_2026-11-17.md`, `scripts/check/cert/sanitizer-matrix.shs` | App / Test | `app-test` | Reuse `XraySpyV1.ingest()`, DHR P2/P4 pin semantics; classify `sanitizer-matrix.shs` strictly as `host_clang_sanitizer_oracle` rather than Simple runtime evidence. |
| **SKLEE & Checked Native Codegen Plug-In Ports** | Reserved `simple_02_sklee.md`, `simple_03_native_codegen.md` | App / `compiler_codegen` | `c-backend` / `app-test` | Define `SpySymbolicProviderPortV1` (lazy worker, analysis-only IDs, no fabricated runtime epoch) and `PreparedNativeCheckVariantManifestV1` (x86-64 SysV + device launch fences) in Track 0 contracts. |
| **Track 2 · Dynloadable SKLEE Provider & Solver** | `src/lib/common/trace/{sklee_profile_strict_v1,sklee_engine_v1}.spl`, `src/lib/nogc_sync_mut/trace/spy_sklee_dynloader_v1.spl`, `src/compiler/00.common/_Attributes/layout_attrs.spl`, `src/compiler/10.frontend/sanitize_attrs_v1.spl` | `simple_common` + `simple_nogc_sync_mut` + `compiler_front` | `std-diagnostics` / `c-frontend` | **100% Lazy Dynloadable:** Zero eager load in ordinary builds or concrete `spy profile/enable/status/findings/disable`; admits `simple_spy_analysis_plugin_v1` via private-staged double-SHA-256 `DynLib` lease + strict `simple.spy/sklee-v1` parser + hash-consed `QF_BV` solver & witness replay (`SK-01..24`). |
| **Track 3 · Host-Default Static Binary Gen & Highly-Dynloadable Codegen** | `src/lib/common/rt_base/codegen_contracts_v1.spl`, `src/compiler/00.common/backend_plugin/dynload_policy_v1.spl`, `src/compiler/70.backend/backend_plugin/{loader,registry,highly_dynloadable_v1}.spl`, `src/compiler/70.backend/backend/native/{mod,mach_inst,regalloc,encode_x86_64,checked_native_pilot_v1}.spl` | `simple_common` + `compiler_front` + `compiler_codegen` | `std-rt-base` / `c-common` / `c-backend` | **Residency Split:** Only host-architecture default `native` scalar AOT binary gen (`x86_64` ELF64 on x86-64 Linux, etc.) stays statically resident; cross-ISA (`aarch64`/`riscv*`/`macos`/`windows`), GPU (`cuda`/`vulkan`/`opencl`/`hip`), source emitters (`wasm`/`c`/`lua`/`vhdl`/`lean`/`byl`), and heavy IR backends (`llvm`/`cranelift`) route via `DynamicBackendPluginLease` (`simple_backend_plugin_v1`), rejecting `compile_native_stub` empty ELFs (`CG01..24`). |

---

## 2. Twelve Carbon Architectural Findings & Mandatory Corrections (`SPY-C1`–`SPY-C12`)

| ID | Severity | Audit Finding / Live Risk | Mandatory Carbon Correction |
|---|---|---|---|
| **SPY-C1** | **P0** | `c-mir` and `c-loader` in `compiler_app_unit_deps.txt` depend on `std-rt-base`, **not** `std-diagnostics`. Importing `std.common.trace.*` from MIR or loader would fail `check-compiler-app-unit-graph.shs`. | Place `SemanticOriginV1`, `MirCheckOpDescV1`, `BuildCheckManifestV1`, and `checked_ops_v1` predicates in `src/lib/common/rt_base/` (registered `dir common rt_base rt-base` in `unit_map.txt`); keep `std-diagnostics` (`common/trace/`) consuming `std-rt-base` inward. |
| **SPY-C2** | **P0** | `src/lib/nogc_async_mut/{sanitizer,mem_tracker}` currently `export use nogc_sync_mut...`, creating a reverse edge against `carbon_lib_packs.sdn` (`simple_nogc_sync_mut -> simple_nogc_async_mut`). Also `san_enable_all`/`san_disable_all` omit LSan, and `sanitizer/mod.spl` re-export sections are empty. | Move the authoritative bounded shadow core + refcounted `TrackerConsumerLeaseV1` into `src/lib/nogc_async_mut/{sanitizer,mem_tracker}`; convert `nogc_sync_mut`, `gc_sync_mut`, and `gc_async_mut` to strict inward-forwarding facades; populate all re-exports; reconcile LSan consumer-lease semantics (`S01`, `S09`, `S30`). |
| **SPY-C3** | **P0** | Seven live defects in `nogc_sync_mut/sanitizer/{asan,ubsan,lsan}/mod.spl`: `UBSAN_MIN_I64` off-by-one (`-9223372036854775807`), missing `I64_MIN / -1`, `ubsan_shl_i64` returning `a` instead of `a << shift`, post-event host overflow UB, first-match `asan_find_index`, overflowing `offset + access_size`, and unrefcounted `lsan_enable`/`lsan_disable`. | Fix all 7 defects cleanly over `checked_ops_v1` + generational `ObjectDirectoryV1` (`(addr_space, allocator_id, slot, generation)`), using overflow-safe `offset <= extent and width <= extent - offset` (`S02`, `S03`, `S05`, `S25`). |
| **SPY-C4** | **P0** | Adding Spy session/SKLEE/sanitizer subcommands directly into `src/app/cli/` risks breaching `CLI_MAIN_CLOSURE_CEILING = 1669` and `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`, and desyncing `help_surface_generated_data.spl`. | Keep all new Spy verbs inside `src/app/spy/` (`cli_run_file` dispatch at `main_and_help.spl:761`, `0` files added to `cli_main`); update `command_registry.spl` + refresh `help_surface_generated_data.spl` SHA-256 receipts (`CID-C1`). |
| **SPY-C5** | **P0** | `observer_config_v1.spl:138` calls `root.len() != 1`, which returns `-1` under Stage-2 native `Dict.len()`, and Report 0/1 SDN configs need `strict_v1` compliance without pointer-order comparison bugs (`CID-C3`). | Fix `root.keys().len()` at `observer_config_v1.spl:138`; enforce `sdn_parse_strict_v1`, `d.keys().len()`, local `Dict` mutation, byte-lexicographic `sdn_canonical_key_order`, and quoted `:`/`=` scalars in all new Spy/sanitizer/index schemas (`SPY-14`). |
| **SPY-C6** | **P1** | `@sanitize("address", "undefined")` uses quoted strings whereas PR #15952 standardized closed-domain tags as bare identifiers (`@sanitize(address, undefined)`), and recursive instrumentation of sanitizer hooks causes infinite loops. | Register `@sanitize` and `@no_sanitize` in `AttrTagDomainKind.Closed` (accepting canonical bare tags AND legacy quoted tags via `SPL-TAG-001` EasyFix; mandatory `reason:` on `@no_sanitize`; required bounds checks non-suppressible); add `*.sanitizer.*` and `common.rt_base.checked_ops*` to `XRAY_NEVER_MODULE_PREFIXES` (`S22`, `S23`). |
| **SPY-C7** | **P1** | `MirInterpreter` (`mir_interpreter.spl:1900`) disables `ExecIR` globally whenever `strict_mode` is set, preventing selective checked-vs-fast execution within one process (`S28`). | Add `SpyInterpPlanSnapshotV1` per-function check selection in `MirInterpreter`; dispatch checked tree-walk only for selected entries (or when `strict_mode` is globally forced) while preserving `ExecIR` for unselected functions and reporting executing engine per function. |
| **SPY-C8** | **P1** | PR #15945's `rt_mem_trace_append_array` enforces a strict `4,096`-byte per-record cap on `O_EXCL \| O_NOFOLLOW` binary fds; large unframed findings or compiler-side file I/O would fail or violate `compiler-sync-io-audit.shs`. | Design `*.spy.evd` with a 64-byte stream header + 32-byte frame headers bounding every frame to `<= 4,032` B (`<= 4,000` B payload + XXH3-64), written only from runtime/app owners (`0` sync file I/O in `src/compiler/**`), with atomic `*.spy.idx.sdn` publication after child close (`SPY-08`). |
| **SPY-C9** | **P1** | `app-test` (`src/app/spy`) does **not** depend on `app-dap` (`src/app/cli_debug`), yet `simple spy enable --session ID` must coordinate with `DebugServiceBackendV1`. Also suspended fibers can outlive 8 code-generation swaps (`HOT_SWAP_CAPACITY = 8`). | Exchange typed `SpyControlRequestV1` / `SpyActivationReceiptV1` (defined in `std-diagnostics`) through `<root>/<daemon>/<sid>/spy/` IPC files; separate `map_epoch`, `code_generation`, and `activation_epoch`; carry `HotSwapRead` across fiber suspend/resume with explicit 8-slot backpressure (`SPY-04`, `SPY-05`, `SPY-06`, `SPY-15`). |
| **SPY-C10** | **P1** | Current `msan/mod.spl` tracks 1 bool per string and `tsan/mod.spl` tracks OS `g_tsan_current_thread` without happens-before clocks, unsuitable for late attach, overlapping `memmove`, or migrating fibers (`S14`, `S15`, `S26`, `S27`). | Implement lazy 4 KiB 2-bit-plane `MsanTwoPlaneLeafV1` (`Defined` / `KnownUninit` / `UnknownHistory` + snapshot-staged `memmove`) and `TsanFastTrackEngineV1` keyed by logical task generation (`write_epoch` + `read_epoch`/`reader_vector` + release/acquire completion tokens). |
| **SPY-C11** | **P1** | Without explicit Track 2/3 ports and DHR/C4 alignment, SKLEE or native codegen could fabricate runtime epochs, bypass `JoinpointSlotTable`, or conflate host Clang sanitizer jobs with Simple runtime coverage. | Keep `AnalysisOnly` sessions without runtime observation epochs (`runtime_epoch: None`), link replays via `(analysis_id, witness_id, witness_sha256)`, reuse `JoinpointSlotTable` for prepared native cutover, and isolate C4 `sanitizer-matrix.shs` as `host_clang_sanitizer_oracle`. |
| **SPY-C12** | **P1** | Adding bare `i64`/`bool` parameters to new public APIs trips `check-primitive-api-added.shs`, `Option == nil` trips `check-nil-option-reader-mix.shs`, and `pub` edits in `src/lib/*` or `src/compiler/*` without pack bumps fail `build-carbon-libs.shs --check-versions`. | Wrap all new public IDs/counts in typed structs/enums (`SemanticBuildIdV1`, `SpySessionIdV1`, `ByteExtentV1`); use `.is_some()` / `.is_none()` / `match` exclusively; execute planned `carbon_lib_packs.sdn` version bumps per implementation wave. |
| **SPY-C13** | **P0** | Eagerly linking or initializing SKLEE symbolic state or Z3 subprocesses inside `src/app/spy/main.spl` or `src/compiler/**` would breach `CLI_MAIN_CLOSURE_CEILING`, couple `c-mir` to solvers, and violate `SK-01`/`SK-17`/`SK-18`. | Gate SKLEE strictly behind `SPY_ANALYSIS_PLUGIN_ENTRY_SYMBOL_V1 = "simple_spy_analysis_plugin_v1"` in `spy_sklee_dynloader_v1.spl` (`load_count == 0` until `spy sklee` runs); keep `sklee_profile_strict_v1` & `sklee_engine_v1` pure in `std-diagnostics` with explicit `MissingSolver` fallback when `z3` is absent (`SK-01`, `SK-24`). |
| **SPY-C14** | **P0** | `compiler/70.backend/backend/native/mod.spl` contains a catch-all `compile_native_stub` emitting empty ELF bytes, and `registry.spl` treats cross-ISA, GPU, and heavy backends alongside host-default native without enforcing dynamic residency (`CG02`, `CG09`). | Introduce `CodegenLoadResidencyV1` (`HostDefaultStaticResident` vs `DynloadRequired`) in `std-rt-base/codegen_contracts_v1.spl` and `dynload_policy_v1.spl` so ONLY host-default `native` scalar binary gen is static-resident while cross-ISA/GPU/source/heavy backends use `DynamicBackendPluginLease`, and `validate_native_object_bytes_v1` rejects stub/empty ELFs. |
| **SPY-C15** | **P1** | Track 2 witness replay and Track 3 cache keys must separate code-affecting inputs from session epochs while breaking `(a,b)->(b,a)` edge swaps (`CG17`) and verifying post-regalloc `CMP..Jcc`/caller-save invariants (`CG04`, `CG18`). | Implement epoch-invariant `compute_codegen_cache_key_v1`, `resolve_parallel_edge_moves_v1`, `classify_x86_64_sysv_args_v1`, and `verify_mach_function_post_regalloc_v1` operating over real `MachModule`/`MachFunction`/`EncodedFunction` structures. |
| **SPY-C16** | **P1** | `c-backend` (`src/compiler/70.backend/`) cannot import `c-driver`/`c-loader`/`c-interp` and cannot add synchronous file I/O (`compiler-sync-io-audit.shs`). | Keep all pure lowering, SIMD/GPU math, and PC-map types in `std-rt-base/codegen_contracts_v1.spl`, pure policy in `c-common/backend_plugin/dynload_policy_v1.spl`, in-memory `MachModule`/ELF checks in `70.backend/**` (0 file I/O), and CLI/atomic witness files in `nogc_sync_mut/trace` + `src/app/spy/`. |

---

## 3. Unified Carbon Wave Execution Blueprint (`WP-0A`–`WP-0E` & `WP-1A`–`WP-1E`)

| Wave | Scope & Target Owners | `carbon_lib_packs.sdn` Bump | Primary Exit Gate |
|---|---|---|---|
| **WP-0A · Contracts, `std-rt-base` & Fixtures** | `src/lib/common/rt_base/{semantic_origin_v1,checked_ops_v1}.spl`, `unit_map.txt`, `src/lib/common/trace/{spy_session_contract_v1,spy_evidence_codec_v1,sanitizer_profile_v1,observer_config_v1}.spl`, `src/lib/common/plugin/aspect_params.spl` | `simple_common` `1.21.0 -> 1.22.0` (`abi_minor: 22`) | `SPY-01`, `SPY-14`, V1 96-byte golden identity, strict profile negative corpus (`0` provider loads), `check-lib-unit-graph.shs` PASS, `REQ-JNT-001` pool fixture published. |
| **WP-1A · Sanitizer Pack Inversion & Bug Fixes** | `src/lib/nogc_async_mut/{sanitizer,mem_tracker}/**`, `src/lib/{nogc_sync_mut,gc_async_mut,gc_sync_mut}/{sanitizer,mem_tracker}/**` facades | `simple_nogc_async_mut` `1.15.0 -> 1.16.0`, `simple_nogc_sync_mut` `1.32.1 -> 1.32.2`, `simple_gc_sync_mut` `1.4.0 -> 1.4.1`, `simple_gc_async_mut` `1.13.0 -> 1.13.1` | Zero `nogc_async_mut -> nogc_sync_mut` back-edge; all 7 ASan/UBSan/LSan defects fixed; `S01`, `S03`, `S05`, `S09`, `S30` PASS; legacy cooperative API specs green. |
| **WP-0B + 1B · Checked Interpreter Pilot & Tags** | `src/compiler/00.common/_Attributes/{decl_attrs,attribute_schema_v1}.spl`, `src/compiler/80.driver/driver_xray_policy.spl`, `src/compiler/95.interp/{mir_interpreter,spy_checked_dispatch_v1}.spl`, `src/app/spy/**` | `compiler_front` `1.12.0 -> 1.13.0`, `compiler_interp` `1.3.0 -> 1.4.0`, `compiler_driver` `1.26.0 -> 1.27.0` | `SIMPLE_STRICT_INTERP=1` + `simple spy enable/status/findings/disable` on LLVM-free host; `S02` stale handle caught before read; `S04`, `S06`, `S19`, `S22`–`S24`, `S28`, `SPY-02`, `SPY-13` PASS. |
| **WP-0C · Broker IPC, Partial Attach & Binary Evidence** | `src/app/cli_debug/{debug_broker_adapter_v1,spy_broker_endpoint_v1}.spl`, `src/app/spy/**`, `src/lib/common/trace/spy_evidence_writer_v1.spl` | None (app-only; or `simple_common` `1.22.1` if writer in common) | `*.spy.evd` written via `rt_mem_trace_append_array` (`<= 4,032` B frames), atomic `*.spy.idx.sdn`, torn-tail recovery (`SPY-08`), `(request_id, request_digest)` commit retry (`SPY-05`, `SPY-15`), `SPY-04`, `SPY-07`, `SPY-17`, `S08`, `S21` (1,000-session soak) PASS. |
| **WP-1D · History Engines (MSan, TSan, LSan)** | `src/lib/nogc_async_mut/sanitizer/{msan_two_plane_v1,tsan_fasttrack_v1,lsan_reachability_v1}.spl` + facades | `simple_nogc_async_mut` `1.16.0 -> 1.17.0` | Independent gates for MSan (`S14`, `S26`), FastTrack TSan (`S15`, `S16`, `S27`), and LSan (`S17`, `S29`), plus `SPY-10` pre-attach unknown-history disclosure. |
| **WP-0D + 1C · Prepared Native Provider & AOT/JIT Parity** | `src/compiler/99.loader/{joinpoint_slots,hot_swap_pin}.spl`, `src/compiler/70.backend/**`, `src/lib/common/trace/observer_resident_admission_v1.spl` | `compiler_codegen` `1.11.0 -> 1.12.0`, `compiler_driver` `1.27.0 -> 1.28.0` | Qualified x86-64 SysV Linux receipt; `JoinpointSlotTable` + 8-slot `HotSwapSlot` fiber pin test (`SPY-03`, `SPY-06`, `SPY-11`, `S10`–`S13`, `S25`); `<= 2%` throughput / `<= 5%` text growth gate (`SPY-12`, `S20`) PASS. |
| **WP-0E + 1E · Cross-Track Joint Integration & Device/TUI/GUI** | `src/app/spy/**`, Track 2 (`simple_02_sklee.md`) & Track 3 (`simple_03_native_codegen.md`) integration, TUI/GUI Spy views | Per Track 2/3 specs | Single root index joining Track 1 + Track 2 witness + Track 3 native x86-64 on `REQ-JNT-001` (`gen 1/17` vs `gen 2/41`) and `REQ-JNT-002` (`[0, 1, 2, 4]` x 16 masks), plus `SPY-09`, `SPY-16`, `S07`, `S18`, and Carbon 20-pt UI check. |
| **WP-2A..2E · Dynloadable SKLEE (`SK-01..SK-24`)** | `src/lib/common/trace/{sklee_profile_strict_v1,sklee_engine_v1}.spl`, `src/lib/nogc_sync_mut/trace/spy_sklee_dynloader_v1.spl`, `@sklee` attr parser | Included in `simple_common 1.23.0`, `compiler_front 1.13.0` | `simple.spy/sklee-v1` strict parser, `bucket_boundary` (`x=9 -> 11` & `<=11` 0-finding), `QF_BV` SMT2 + hash collision check, lazy `simple_spy_analysis_plugin_v1` dynload (`0` load on non-SKLEE), witness recovery & replay (`SK-01..24`). |
| **WP-3C0..3C5 · Host-Default Static + Highly-Dynloadable Codegen (`CG01..CG24`)** | `src/lib/common/rt_base/codegen_contracts_v1.spl`, `src/compiler/00.common/backend_plugin/dynload_policy_v1.spl`, `src/compiler/70.backend/backend_plugin/highly_dynloadable_v1.spl`, `src/compiler/70.backend/backend/native/checked_native_pilot_v1.spl` | `compiler_codegen` `1.12.1 -> 1.13.0` (`abi_minor: 13`) | Host-default `native` static vs cross-ISA/GPU/source/heavy dynload residency, `compile_native_stub` refusal, edge-move cycles (`CG17`), SysV ABI + regalloc verifier (`CG04`/`CG18`), 2-stage PC map (`CG19`), masked SIMD (`CG10`/`CG21`), odd+1 GPU kernel (`CG12`/`CG22`/`CG23`). |

---

## 4. Risk Register & Mitigations

| Risk | Likelihood | Impact | Mitigation |
|---|---|---|---|
| Moving sanitizer implementation to `nogc_async_mut` breaks existing `use std.nogc_sync_mut.sanitizer...` imports | Medium | Build/test failures | Keep exact module paths and function names in `nogc_sync_mut/sanitizer/*` as `export use nogc_async_mut.sanitizer...` thin facades; verify with existing `sanitizer_spec.spl`. |
| `*.spy.evd` finding payload exceeds `rt_mem_trace_append_array`'s 4,096-byte C runtime cap | Medium | Truncated/rejected frames | Bound `payload_len <= 4000` (max frame `4032` B) in encoder; store long stack/inline provenance chains in normalized manifest table referenced by `origin_id`. |
| `Dict.len()` bug (`-1` on Stage-2 native) silently rejects valid `simple.sanitizer/profile-v1` payloads | High | False `InvalidArgument` on native | Mandate `d.keys().len()` in all SDN decoders (`observer_config_v1.spl:138` + new profile decoders) per `CID-C3`. |
| Global `ExecIR` disable in `mir_interpreter.spl` skews prepared/selective cost measurements (`S28`) | High | False perf regression | Replace global `not self.strict_mode` guard with per-entry `SpyInterpPlanSnapshotV1` check and report active engine per executed function. |
| Sanitizer runtime hooks recursively instrument themselves under `--xray` / `--spy` | Medium | Stack overflow / hang | Add `*.sanitizer.*` and `common.rt_base.checked_ops*` to `XRAY_NEVER_MODULE_PREFIXES` and verify with `S30` reentrancy fixture. |

## 5. Landing Status on `release/1.0.0` (2026-12-11)

Landed in three steps: PR #16023 (lane, with the cooperative facades restored
to their release content), PR #16046 (compile fix and an unused module), and
the WP-1A follow-up that carries the rows marked "follow-up" below. Read this
section before treating any row above as done.

| Item | State | Detail |
|---|---|---|
| **SPY-C2 / WP-1A pack inversion** | Landed (follow-up) | The cooperative sanitizer and `mem_tracker` implementations moved verbatim into `nogc_async_mut`; `nogc_sync_mut` is re-export facades. No `nogc_async_mut -> nogc_sync_mut` reference remains in those packages. Public signatures and behaviour are unchanged; the 17 legacy cooperative specs were executed before and after the move and pass. The first attempt (rewritten facades with different signatures) was not landed. |
| **SPY-C3 UBSan defects** | Landed (#16023) | `UBSAN_MIN_I64`, `I64_MIN / -1`, `ubsan_shl_i64`, post-event overflow, over `checked_ops_v1`. |
| **SPY-C3 ASan defects** | Landed (follow-up) | Newest-record lookup for a reused allocation id; bounds check that never forms `offset + size`. `asan_reuse_and_bounds_spec.spl` was observed failing (0 of 2) before the fix and passing (2 of 2) after. |
| **SPY-C3 LSan refcount** | Landed (follow-up) | `lsan_enable`/`lsan_disable` hold their own `lsan` tracker lease. Exercised natively by the qualification probe; its interpreter scenario is blocked (see below). |
| **LSan in `san_enable_all` / `san_disable_all`** | Landed (#16023) | All root facades. |
| **Refcounted tracker lease** | Landed (#16023) | `nogc_async_mut/mem_tracker/lease_v1.spl`. |
| **WP-1D history engines, object directory** | Landed as additive `_v1` modules | Not wired into the cooperative facades. Object-directory rollover no longer rekeys onto a live explicit slot. |
| **SKLEE pool fixture analysis** | Landed (follow-up) | `sklee_analyze_pool_fixture_v1` runs both input choices through `check_object_generation_v1` and reports what that check rejects. It still analyses the built-in pool model only; profile-driven analysis is `sklee_engine_v1`. |
| **Interpreter module guard** | Landed (follow-up) | `MirInterpreter.set_spy_plan_v1(plan, module_name)` and the selection guard now receive the module name. A scenario that constructs two interpreters fails when the argument is reverted to `""`. |
| **Leak-dump parser** | Landed (follow-up) | `parse_leak_dump` skips rows whose id or size is not an integer instead of recording 0. `stage4_mem_tracker_parse_contract.spl` exited 71 on `release/1.0.0`; it exits 30 (success) now, natively and under the seed. |
| **Sync-tier facades** | Verified (follow-up) | `sync_facade_forwarding_spec.spl` and a native entry drive the cooperative API through `std.nogc_sync_mut.*` and show it shares state with the async path. |

Executed-spec state (Rust seed runner, interpreter mode; the pure-Simple CLI is
not deployed on the working host):

- 17 legacy cooperative sanitizer / `mem_tracker` specs: pass.
- 14 lane specs (12 original, the ASan regression spec and the sync-facade
  spec): pass in full, on a seed that registers the `spl_memtrack_*` externs
  (`doc/08_tracking/bug/seed_interp_memtrack_externs_unregistered_2026-12-11.md`,
  fixed in source). On a seed built before that fix, the two tracker-lease
  scenarios in `sanitizer_facade_lease_spec.spl` and
  `spy_broker_and_evidence_recovery_spec.spl` fail with `unknown extern
  function`.
- `leak_check_owner_imports_spec.spl` fails one scenario on `release/1.0.0`
  independently of this lane (neither the spec nor `90.tools/leak_check` is
  touched by it).

Spec manuals: the 14 lane manuals under `doc/06_spec` are `spipe-docgen`
output (0 stubs) with a `## Provenance` line carrying the spec's SHA-256
appended, because `sspec_maintain` judges a manual current by that hash and
docgen does not emit it. Regenerate with:

```sh
simple spipe-docgen <spec> --output doc/06_spec --no-index
printf '\n## Provenance\n\nSource: `%s`; SHA-256: `%s`.\n' <spec> "$(sha256sum <spec> | cut -c1-64)" >> <manual>
```

Still open:

- **Interpreter-side Spy selection has no production path.** `MirInterpreter`
  itself has no production instantiation on `release/1.0.0`: outside
  `95.interp` it is constructed only by specs. `set_spy_plan_v1` therefore has
  no production caller, and wiring one belongs with whichever change makes the
  MIR interpreter a production engine.
- `spy_broker_endpoint_v1`, `sanitize_attrs_v1`, `checked_native_pilot_v1`,
  `spy_variant_switch_v1` and `lsan_reachability_v1` are imported only by specs
  and probes.
- Spec evidence is seed-run; re-run on a deployed self-hosted binary.
- `driver_xray_policy.spl` loads and runs under the seed; a native build of its
  719-module driver closure with the Stage-2 capsule has not completed.
- Review notes without a reproducing spec yet: `tsan_fasttrack_v1.spl` clock
  snapshot aliasing; `checked_ops_v1.spl` lanes at index 64 and above;
  `core_engine_v1.spl` shadow cost not refunded on free.
- Not from this lane: the compiler/app unit graph reports a new back edge in
  `src/app/test/capture_receipt_driver.spl` (PR #16053).

## Qualification Evidence

- Stage-2 native binary qualification across `simple_spy`, `spy_native_qual_probe`, `spy_codegen_x86_probe`, `VmRSS` leak soaks, 30-pair AB/BA codegen parity, 12/12 SPipe `app.sspec_maintain` `100/100` verdicts, and `--deliberate-red` non-vacuity checks: [spy_sessions_and_sanitizers_native_qualification_2026-12-11.md](../../08_tracking/evidence/spy_sessions_and_sanitizers_native_qualification_2026-12-11.md)
