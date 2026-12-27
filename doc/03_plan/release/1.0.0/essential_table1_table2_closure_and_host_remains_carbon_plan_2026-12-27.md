# Essential Table 1 & Table 2 Full Parallel Carbon Closure Plan + Non-Host Remains (`release/1.0.0`, 2026-12-27)

- **Baseline SHA:** `68f81c2536f69d8fb0bc3bb9f6ae89bf23fdee89` (`origin/release/1.0.0`)
- **Authoring Host:** `linux_aarch64` (`rustc`/`cargo`, `clang-18`, `clang-23`, `wasm-ld`)
- **Date:** `2026-12-27`
- **Companion Plans:**
  - [essential_compiler_sdk_bug_todo_closure_carbon_plan_2026-12-26.md](essential_compiler_sdk_bug_todo_closure_carbon_plan_2026-12-26.md)
  - [carbon_remaining_bug_todo_closure_replan_2026-12-27.md](carbon_remaining_bug_todo_closure_replan_2026-12-27.md)

---

## 1. Full Parallel Carbon Execution Matrix (Table 1 + Table 2)

All **19** remaining `open` (`1`) and `blocked` (`18`) essential `P1` bugs on `origin/release/1.0.0` are `common` or `configuration_specific` (0 are host-blocked on `linux_aarch64`). They execute across **9 file-disjoint `Gemini Carbon (High)` lanes** (`T1-L1`..`T1-L8` for Table 1, `T2-L9` for Table 2):

| Lane | Table | Branch | Bug ID(s) / TODO | Primary Owned Files | Merge Order |
|---|---|---|---|---|---:|
| `T1-L1` | Table 1 | `work/rel100-t1-l1-return-type-20261227` | `declared_return_type_not_enforced_2026-08-09`, `caret_gateway_question_mark_passes_parser_error_2026-12-25` | `src/app/{scv,llm_caret}` (synced from `ormastes/simple-caret-suite` PR), `src/compiler/30.types/type_infer/inference_expr.spl` | 1 |
| `T1-L2` | Table 1 | `work/rel100-t1-l2-hir-tuple-ret-20261227` | `native_undeclared_return_tuple_shifted_2026-12-24` | `src/compiler/20.hir/hir_lowering/_Items/module_callable_types.spl` | 2 |
| `T1-L3` | Table 1 | `work/rel100-t1-l3-mir-join-u8-20261227` | `native_join_on_non_text_elements_prints_only_separators_2026-12-24`, `bound_u8_copy_unpacked_on_freestanding_and_wasm_2026-12-25` | `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`, freestanding/wasm `rt_array_clone` / `rt_byte_array_new_len` | 3 |
| `T1-L4` | Table 1 | `work/rel100-t1-l4-mir-eq-20261227` | `native_container_struct_tuple_equality_by_address_2026-12-23`, `native_optional_list_copy_unequal_inside_containers_2026-12-23` | `src/compiler/50.mir/_MirLoweringExpr/switch_*`, generic `==` lowering | 4 |
| `T1-L5` | Table 1 | `work/rel100-t1-l5-u64-unit-20261227` | `native_declared_list_of_u64_prints_address_2026-12-24`, `native_untyped_param_cast_of_unit_gives_address_2026-12-25` | `src/runtime/runtime_native.c`, `src/compiler_rust` unsigned ops, `src/compiler/50.mir/mir_lowering_stmts.spl` (unit cast) | 5 |
| `T1-L6` | Table 1 | `work/rel100-t1-l6-seed-struct-copy-20261227` | `todo #1221`, `dict_struct_key_identity_keyed_copied_key_misses_2026-09-13`, `seed_native_struct_copy_lost_when_type_not_imported_2026-12-25`, `seed_returned_struct_field_is_not_copied_2026-12-25`, `seed_struct_in_list_tuple_or_optional_is_not_copied_2026-12-25` | `src/runtime/runtime_native.c` (struct-only marker), `src/compiler_rust` Cranelift/LLVM struct alloc/copy, pure-Simple backend marker | 6 |
| `T1-L7` | Table 1 | `work/rel100-t1-l7-dup-symbols-20261227` | `duplicate_public_symbols_differing_return_types_jit_misdispatch_2026-08-09` | `src/lib/nogc_sync_mut/**`, `src/lib/nogc_async_mut/**` (dedup / re-export consolidation) | 7 |
| `T1-L8` | Table 1 | `work/rel100-t1-l8-mir-m6-ownership-20261227` | `native_dropped_array_never_freed_rc78_2026-12-23`, `native_array_store_shares_source_2026-12-23`, `native_returned_struct_is_not_copied_2026-12-26`, `native_record_element_binding_shares_2026-12-23`, `native_returned_array_param_aliases_caller_2026-12-23` | `src/compiler/50.mir/array_move/**`, `src/compiler/50.mir/mir_lowering_stmts.spl`, `src/compiler/50.mir/_MirLowering/function_lowering*.spl` | 8 |
| `T2-L9` | Table 2 | `work/rel100-t2-l9-phase-bugs-20261227` | `text_index_char_compiler_codegen_switch_held_2026-11-03`, `caret_cs_jit_lane_never_frees_rss_growth_2026-11-14` | `rt_string_index_char` + env-gated `SIMPLE_TEXT_INDEX_CHAR=1` switch + lexer migration; `src/compiler/50.mir/array_move/rc_retain_v1.spl` | 9 |

### Serial Land-First, Verify, and Close Protocol
1. **Code PR first (single writer for shared files):** Each lane commits ONLY inside its own isolated worktree without touching `config/build/carbon_lib_packs.sdn`, `config/build/*.csm`, or `doc/08_tracking/todo/todo_db.sdn`.
2. **Serial merge queue (Session A):** Rebase onto `origin/release/1.0.0`, run `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`, bump any required pack versions, run `sh scripts/check/reseal-sdn-crc32.shs config/build/carbon_lib_packs.sdn` (strictly **1** `.csm` sidecar per `.sdn`), run targeted `--no-session-daemon` specs + `run-gate-tier.shs --tier local`, post exact-head review, merge with `--admin --merge --match-head-commit <sha>`, delete remote branch, cancel queued `Required Gates`, confirm `DUP_COUNT=0`.
3. **Honest Tracking v2 §9 + CU-015 Closure Pass:** Once code PRs land on `origin/release/1.0.0`, close each verified bug with ≥2 distinct passing `_spec.spl` receipts, canonical `component_id`, `confidence=reviewed`, `root_owner_ref`, `review_ref`, `source_sha`, `artifact_digest`, `executed_count > 0`, `environment_id`, zero `fail` receipts, matching `.md` `Status: CLOSED (2026-12-27)`, and single resealed `.xxh3_*.csm` sidecar. Bugs whose final acceptance criterion strictly requires a future qualified Stage-2/3/4 binary cut remain honestly `verification_pending` until that binary lands.
4. **Hard invariants:** Strict `file -> obj` only (`SIMPLE_FILE_WORKERS=1`); never touch protected P3/P4 bootstrap scripts; never push `v1.0.0` tag or publish final stable release without explicit owner approval.

---

## 2. Essential Remains Matrix — Non-`linux_aarch64` Hosts & Special Hardware

Extracted directly from `doc/08_tracking/bug/db/*.sdn` and `doc/08_tracking/todo/todo_db.sdn` on `origin/release/1.0.0` (`68f81c2536f69d8fb0bc3bb9f6ae89bf23fdee89`).

| Host / Environment | Essential `P0`/`P1` Bugs | Essential `P0`/`P1` TODOs | Status Classification |
|---|---:|---:|---|
| **Windows (`x86_64` / MinGW / MSVC)** | 3 | 19 | Host-gated (Windows Stage-3/4 & CI) |
| **macOS (`arm64` / `x86_64`)** | 1 | 4 | Host-gated (macOS runner / Darwin) |
| **FreeBSD** | 2 | 3 | Host-gated (FreeBSD guest / CI) |
| **Linux `x86_64`** | 5 | 1 | Host-gated (`x86_64` native runner) |
| **Special HW (`Cosmos+` / GPU / physical lab)** | 1 | 19 | **ACTUAL BLOCKED** (physical hardware / lab fixture required) |
| **Multi-platform / Cross-OS Matrix** | 3 | 16 | CI matrix gated (`phase-ladder.yml` / `platform-wide-rc.yml`) |

### 2.1 Windows (`x86_64` / MinGW / MSVC)
**Bugs (3):**
| Sev | Status | Bug ID | Component | Summary |
|---|---|---|---|---|
| `P1` | `verification_pending` | `jit_ui_session_widget_props_read_back_empty_2026-12-23` | `core_lib.ui` | Under the JIT the ui.web session loses widget properties |
| `P1` | `verification_pending` | `nativeall_process_capture_tuple_provider_missing_2026_11_06` | `core_lib.sffi` | Nativeall lacks the process capture tuple export and consumer does not release result bloc |
| `P1` | `verification_pending` | `windows_stage2_tests_exceed_hosted_job_limit_2026-12-23` | `bootstrap.ci` | Windows Stage 2 compiler tests cannot finish inside the 6 h hosted job |

**TODOs (19):**
| Pri | Status | TODO ID | Component | Summary |
|---|---|---|---|---|
| `P1` | `blocked` | `#365` | `core_lib` | Qualify shared Simple Container providers on Windows Server Linux FreeBSD and macOS with SDN re |
| `P1` | `blocked` | `#725` | `toolchain.bootstrap_seed` | Rebuild and admit self-hosted release/1.0.0 compiler artifacts on native Windows and Linux incl |
| `P1` | `blocked` | `#727` | `compiler.driver` | Build M00 M10 M20 and M30 independently in default and release-small profiles; validate exact b |
| `P1` | `blocked` | `#728` | `runtime.memory` | Qualify direct-startup measurement on native Windows and Linux with explicit short-process peak |
| `P1` | `blocked` | `#730` | `jit` | Qualify source JIT and interpreter on admitted Windows and Linux CLI; enforce strict native exe |
| `P1` | `blocked` | `#1137` | `toolchain` | "(r100-bootstrap-benchmark-r6-r7) Run R6-R7 of release_1_0_0_bootstrap_benchmark_handover_2026- |
| `P1` | `blocked` | `#1596` | `toolchain.packaging` | "Publish the Windows SDK as sdk-1.0.0-rc.2 with Linux and test the download. Order: publish the |
| `P1` | `blocked` | `#1604` | `apps.ui.web` | Execute and verify Waves 2-3 and W3-Post 100% on Linux Ubuntu 26.04.1 LTS GNOME (wayland-0/XWay |
| `P1` | `blocked` | `#1605` | `apps.ui.web` | Execute and verify Wave 4 theme/renderer/WM parity 100% on Linux Ubuntu 26.04.1 LTS GNOME (wayl |
| `P1` | `verification_pending` | `#347` | `compiler.driver` | Reduce source snapshot admission and materialization cost while preserving dependency invalidat |
| `P1` | `verification_pending` | `#726` | `linker` | Qualify normal native-build MinGW runtime archive and CRT formatter path on the rebuilt release |
| `P1` | `verification_pending` | `#862` | `compiler.driver` | Qualify Windows Phase 3a and Phase 3b with the .shs static host backend build and XRay. Verify |
| `P1` | `verification_pending` | `#919` | `toolchain.cli` | "Windows release/1.0.0 native self-hosted P3a->P3b->P4a->P4b build, deploy to bin/release/x86_6 |
| `P1` | `verification_pending` | `#929` | `toolchain.build_runner` | "Real Windows P2->P3->P4 build with main.spl entry (llvm-mingw UCRT, LLVM backend): produce bin |
| `P1` | `verification_pending` | `#931` | `testing.test_runner` | "Windows full test sweep rerun on the new P4 binary: zero SHARED-SCHEDULER-FAILED and OWNED-COM |
| `P1` | `verification_pending` | `#1136` | `toolchain.bootstrap_seed` | "(r100-bootstrap-p2-p5) Complete R0-R5 of release_1_0_0_bootstrap_benchmark_handover_2026-12-10 |
| `P1` | `verification_pending` | `#1292` | `compiler.backend` | Build and run LLVM and Cranelift production provider DLLs on Windows with identical frontend MI |
| `P1` | `verification_pending` | `#1505` | `testing.spec_runtime` | Fix bug simple_run_any_spec_invalid_operands_ge_windows_2026-12-16: bin/simple run <any spec> f |
| `P1` | `verification_pending` | `#1506` | `compiler.backend` | Fix bug windows_stage4_compiler_backfill_capsule_missing_2026-12-15: Windows P4 Stage-4 link fa |

### 2.2 macOS (`arm64` / `x86_64`)
**Bugs (1):**
| Sev | Status | Bug ID | Component | Summary |
|---|---|---|---|---|
| `P1` | `verification_pending` | `darwin_ci_tools_link_clang_probe_launch_failure_2026-12-23` | `compiler.backend` | macOS CI tools link fails with no clang found although clang is installed |

**TODOs (4):**
| Pri | Status | TODO ID | Component | Summary |
|---|---|---|---|---|
| `P0` | `verification_pending` | `#320` | `compiler.driver` | Qualify macOS jobs=8 below 1000000000 bytes: SCV scratch/cold-batch fixes reduced the focused c |
| `P1` | `verification_pending` | `#960` | `infrastructure.ci` | Qualify macOS release maintenance matrix |
| `P1` | `verification_pending` | `#1103` | `toolchain` | (macos-arm64-slim-rc) Run remaining macOS darwin-arm64 11-binary core-host-slim RC build + loca |
| `P1` | `verification_pending` | `#1493` | `compiler.driver` | Fix bug stage2_matrix_hir_worker_crash_and_internal_timeout_24gb_macos_2026-12-16: Stage 2 matr |

### 2.3 FreeBSD
**Bugs (2):**
| Sev | Status | Bug ID | Component | Summary |
|---|---|---|---|---|
| `P1` | `verification_pending` | `smf_aarch64_elf_relocations_dropped_2026-11-13` | `toolchain.bootstrap_seed` | Every compiled .smf crashes on aarch64 Linux (SIGBUS on print("hi")): object_parser map_re |
| `P1` | `verification_pending` | `stage3_scv_inventory_noncanonical_2026_09_20` | `compiler.driver` | Stage 3 SCV source inventory is noncanonical on admitted FreeBSD Stage 2 compiler |

**TODOs (3):**
| Pri | Status | TODO ID | Component | Summary |
|---|---|---|---|---|
| `P1` | `blocked` | `#319` | `toolchain.cli` | After Linux bootstrap succeeds, run canonical FreeBSD QEMU --full and verify the admitted Phase |
| `P1` | `blocked` | `#374` | `platform` | Implement and qualify FreeBSD jail-backed Simple Container lifecycle with selected authority an |
| `P1` | `blocked` | `#961` | `platform.freebsd` | Qualify FreeBSD QEMU release maintenance matrix |

### 2.4 Linux `x86_64`
**Bugs (5):**
| Sev | Status | Bug ID | Component | Summary |
|---|---|---|---|---|
| `P1` | `fixed` | `simpleos_x86_64_self_hosted_kernel_link_refused_2026-12-23` | `simpleos.boot` | Self-hosted compiler cannot link x86_64 SimpleOS kernels |
| `P1` | `verification_pending` | `phase_ladder_linux_runner_lost_unseen_log_block_2026-12-16` | `infrastructure.ci` | Phase Ladder linux-x86_64 rung loses its hosted runner; log ends one 2 MiB block early so |
| `P1` | `verification_pending` | `self_hosted_simpleos_target_native_build_crash_2026-07-11` | `toolchain.cli` | native-build --target x86_64-unknown-simpleos dumps core before writing any cache file or |
| `P1` | `verification_pending` | `simpleos_x86_64_system_call_uses_kernel_heap_for_good_2026-12-24` | `simpleos.kernel` | SimpleOS x86_64: every system call takes kernel heap for good |
| `P1` | `verification_pending` | `starfive_check_deployed_simple_segv_2026-08-15` | `compiler.driver` | Deployed simple check segfaults on StarFive implementation files |

**TODOs (1):**
| Pri | Status | TODO ID | Component | Summary |
|---|---|---|---|---|
| `P1` | `verification_pending` | `#1529` | `infrastructure.ci` | Fix bug phase_ladder_linux_runner_lost_unseen_log_block_2026-12-16: Phase Ladder linux-x86_64 r |

### 2.5 Special Hardware (`Cosmos+` / GPU / Physical Lab) — **ACTUAL BLOCKED**
> **ACTUAL BLOCKED:** Items in this section require physical Cosmos+ hardware, GPU/device targets, or external lab fixtures unavailable on standard CI or `linux_aarch64`. Do not fabricate passes or close without hardware receipts.

**Bugs (1):**
| Sev | Status | Bug ID | Component | Summary |
|---|---|---|---|---|
| `P1` | `verification_pending` | `stage2_compiler_tests_rss_cap_memory_growth_2026-12-24` | `bootstrap.stage2.compiler_tests` | Stage-2 compiler-test matrix grows past any process-tree RSS cap (3 cap kills; memory accu |

**TODOs (19):**
| Pri | Status | TODO ID | Component | Summary |
|---|---|---|---|---|
| `P0` | `blocked` | `#185` | `platform` | POSTPONED until identified Cosmos+ hardware and lab fixtures are available: execute and retain |
| `P1` | `blocked` | `#358` | `infrastructure.ci` | Qualify the local fixed Docker attach fixture with exact bytes and destroy evidence |
| `P1` | `blocked` | `#359` | `infrastructure.ci` | Provision two Linux workers and prove delegated cgroup V4 plus staged distributed execution |
| `P1` | `blocked` | `#361` | `infrastructure.ci` | Integrate signed local build evidence into reporting GitHub job with remote fallback |
| `P1` | `blocked` | `#364` | `infrastructure.ci` | Continue distributed-build host qualification from a clean Linux checkout with two scoped worke |
| `P1` | `blocked` | `#366` | `infrastructure.ci` | Integrate and qualify parallel graph wave dispatch on two Linux workers |
| `P1` | `blocked` | `#372` | `infrastructure.ci` | Publish isolated distributed-build draft PR after GitHub access is restored |
| `P1` | `blocked` | `#491` | `apps.container` | Native re-qualification of the Podman shared-API live spec; owner container owner (root); prere |
| `P1` | `blocked` | `#504` | `infrastructure.ci` | BLOCKED: web render speed parity vs Chrome. Simple measures ~2.1 s/frame Vulkan and ~1.26 s cpu |
| `P1` | `blocked` | `#509` | `compiler.driver` | Remove the @workaround backports from the P4 hand tree (simple-p4-spabtest-20261130: #13146, #1 |
| `P1` | `blocked` | `#775` | `toolchain` | (hosted-origin) Configure approved trusted HTTPS registry origin |
| `P1` | `blocked` | `#776` | `toolchain` | (hosted-writer) Connect verified immutable snapshot dependencies to publisher activation |
| `P1` | `blocked` | `#778` | `toolchain` | (hosted-admission) Qualify publisher registration release admission and moderation |
| `P1` | `blocked` | `#779` | `toolchain` | (hosted-live) Qualify actual live publication and installation on approved HTTPS origin |
| `P1` | `blocked` | `#781` | `infrastructure.ci` | (release-acquisition) Implement authenticated artifact acquisition bound to approved provider i |
| `P1` | `blocked` | `#882` | `toolchain.build_runner` | Owner claude. Build the non-hand-linked Phase 4 binary from P4 source /home/yoon/dev/simple-p4r |
| `P1` | `blocked` | `#885` | `compiler.driver` | Owner claude. Remove the TODO 509 workarounds (@workaround backports in the P4 hand tree) once |
| `P1` | `blocked` | `#986` | `platform.linux` | Restore WSL ubuntu-p2 filesystem health and qualify writable runtime environment |
| `P1` | `blocked` | `#1503` | `developer_tools.mcp` | Register the Codex and Kimi MCP servers via config/mcp/install.shs (sh config/mcp/install.shs) |

### 2.6 Multi-Platform / Cross-OS CI Matrix
**Bugs (3):**
| Sev | Status | Bug ID | Component | Summary |
|---|---|---|---|---|
| `P1` | `verification_pending` | `build11_stage3_compile_context_corruption_2026-08-14` | `compiler.driver` | Stage3 context tuple/reinstall hypothesis requires admitted native verification; queued so |
| `P1` | `verification_pending` | `entry_closure_substring_policy_probe_misdetect_selfhosted_2026-11-13` | `compiler.driver` | Stage-2 matrix 2026-11-13 (pin 47e28950755a): compiler_cli_build 241 phase-3 'missing modu |
| `P1` | `verification_pending` | `seed_emit_object_superlinear_hang_large_module_2026-07-20` | `compiler.backend` | native-build --emit-object never emits IR for a 479-fn module; runs killed at 1h, 3h and 6 |

**TODOs (16):**
| Pri | Status | TODO ID | Component | Summary |
|---|---|---|---|---|
| `P1` | `blocked` | `#368` | `platform` | Qualify Linux rootless Simple Container lifecycle with non-root Podman and real exit/destroy ev |
| `P1` | `blocked` | `#729` | `compiler.optimization` | Run A01-A16 common algorithm suite using equivalent workload semantics and independent correctn |
| `P1` | `blocked` | `#731` | `compiler.driver` | Repair and qualify native entry-object publication on Linux with LLVM and Cranelift including r |
| `P1` | `blocked` | `#738` | `compiler.driver` | Measure and optimize direct Hello World builds through normal admission and cache-hit dispatch |
| `P1` | `blocked` | `#761` | `linker.elf` | (remaining-elf-optional-dso) Qualify pure Simple optional math DSO retention using real emitted |
| `P1` | `blocked` | `#770` | `toolchain` | (linux-compiler) Produce qualified Linux LLVM FullCLI for package filesystem tests |
| `P1` | `blocked` | `#771` | `toolchain` | (linux-update) Execute Git update recovery filesystem SSpec on Linux |
| `P1` | `blocked` | `#772` | `toolchain` | (linux-publication) Execute local registry publication filesystem SSpec on Linux |
| `P1` | `blocked` | `#959` | `infrastructure.ci` | Qualify Linux ARM64 release maintenance matrix |
| `P1` | `verification_pending` | `#448` | `core_lib.crypto` | Qualify native OS AES128GCM wrongoutput and AES256GCM provider link plus actual decrypt authent |
| `P1` | `verification_pending` | `#490` | `apps.os_tools` | Native re-qualification of the Podman session smoke; owner container owner; prereq self-hosted |
| `P1` | `verification_pending` | `#913` | `runtime.abi_sffi` | sffi_receipt_binding_linux_e2e: run the SFFI receipt-to-handle binding specs (unit/integration/ |
| `P1` | `verification_pending` | `#958` | `infrastructure.ci` | Qualify Linux x86-64 release maintenance matrix |
| `P1` | `verification_pending` | `#965` | `core_lib` | Complete credential-storage hardening |
| `P1` | `verification_pending` | `#998` | `toolchain` | Resolve RC75 bootstrap-only producer compatibility with current P3b entry route and retain admi |
| `P1` | `verification_pending` | `#1257` | `linker.object_parsing` | Verify deployed keyed executable rollback, output visibility and backup disk cost during relink |

