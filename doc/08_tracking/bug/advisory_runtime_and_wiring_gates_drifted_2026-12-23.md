# Four advisory gates are red on release: what was added, and by which commit

**Status:** OPEN (P3). A list only; nothing is repaired and no baseline is changed here.
**Date:** 2026-12-23

Run on release/1.0.0 at 505ac18c5c0. None of the four stops a push or a pull request: they run in the extended job, or as
rows with `push_blocking: false`, so each new name went in unseen.

| gate | verdict | older row |
|---|---|---|
| `check-runtime-bundle-duplicate-symbols.shs` | 5 new, 1 stale | `runtime_bundle_duplicate_gate_baseline_drift_2026-08-24` (open) |
| `check-runtime-c-twin-bodies.shs` | 8 new, 11 changed | `runtime_c_twin_first_definition_wins_linux_divergence_2026-10-20` (open) |
| `check-guard-wiring.shs` | 20 new without a caller | `check_script_wiring_orphans_2026-08-01` (open) |
| `check-runtime-source-list-parity.shs` | 55 new files in no baseline | `c_runtime_source_list_parity_unchecked_2026-09-01` (guarded) |

The history of release and main is cut at 2026-12-18. Older commits come from local refs that origin may not have. All
commits have the same author account, so the commit is named, not a person.

## Functions defined in two files of one link

| functions | files | second definition came with |
|---|---|---|
| `rt_mem_trace_append_bytes` | `runtime.c`, `runtime_legacy_core.c` | `f1042bbeb80`, 2026-12-10, fix(spy): append Spy mem markers per sample |
| `rt_string_new` | `runtime_native.c`, `runtime_file_view.c` | `d8006ee1f98`, 2026-10-25, wip: bind provider selection receipts |
| `rt_struct_alloc_typed` | `runtime_memory.c`, `runtime_native.c` | `ddcee9cfa64`, 2026-12-08, fix(jit,runtime,bugs): resolve 3 P2 JIT/seed bugs |
| `rt_struct_type_id`, `rt_struct_check_type` | `runtime_memory.c`, `runtime_native.c` | `a0467b2e4a7`, 2026-12-09, perf(seed): read the struct type id once (searched for the first name only) |

Stale in that baseline: `spl_transient_ptrmap_census_note_v1`.

## Twin bodies

| new | came with |
|---|---|
| `rt_file_clone_extents` | `1953ec93d99`, 2026-12-06, feat(container): ReFS/Dev Drive block clone |
| `rt_install_crash_handler` | `2b67cad35bd`, 2026-11-26, fix(runtime): wire rt_install_crash_handler into runtime_native.c |
| `rt_retained_private_credential_close_v1`, `_error_v1`, `_open_v1`, `_publish_v1`, `_read_v1`, `_state_v1` | `8e0bcf257a9`, 2026-11-07, fix(runtime): expose private credential definitions to native census |

Changed since the review, commit not searched: `rt_enum_new`, `rt_file_copy`, `rt_file_copy_create_excl_no_follow`,
`rt_file_fsync`, `rt_file_publish_noreplace`, `rt_file_write_text_at`, `rt_mmap`, `rt_time_now_unix_micros`,
`spl_arg_count`, `spl_get_arg`, `spl_init_args`.

## Check scripts that nothing calls

| date | commit | subject | scripts below scripts/check/ |
|---|---|---|---|
| 2026-12-20 | `a1506c6b056` | Add native FreeBSD package staging for Simple and SPM | `check-freebsd-pkg-staging.shs` |
| 2026-12-20 | `b8efec527d2` | fix(resource): ignore detached Linux zombies in /proc/<pid>/stat watchdog parser | `check-watchdog-proc-stat-detached-zombie.shs` |
| 2026-12-20 | `f0981245413` | Verify ARM64 guest framebuffer and dirty rectangles through VirtIO-GPU scanout | `check-simpleos-arm64-gpu-scanout.shs` |
| 2026-12-21 | `356fc5694b8` | Preserve the ARM64 EL0 return PC across SVC dispatch and check real fsync calls | `check-simpleos-arm64-el0-fsync.shs` |
| 2026-12-21 | `409df7f0a6a` | Reject unclean FAT32 write grants and preserve ARM64 descriptor flags | `check-simpleos-arm64-fat32-reject.shs`, `check-simpleos-arm64-fd-flags.shs` |
| 2026-12-21 | `77206a18070` | Run the required merge-group tier from the protected workflow | `tests/merge-group-trusted-tier-test.shs` |
| 2026-12-21 | `7b785681851` | Protect the ARM64 EL1 window and bound guest pages beyond the loaded kernel | `check-simpleos-arm64-el1-permissions.shs` |
| 2026-12-21 | `89a170624d4` | Journal SPipe artifact reservations and make provisional settlement retryable | `check-spipe-artifact-ledger.shs` |
| 2026-12-21 | `a89f9e246a4` | Bound ARM64 guest allocations and add durable preopened FAT32 writes | `check-simpleos-arm64-fat32-preopen.shs`, `check-simpleos-arm64-mmap-exhaustion.shs`, `check-simpleos-arm64-ram-fd.shs` |
| 2026-12-21 | `cbca409a58c` | Separate ARM64 boot ELF code, constants and writable load segments | `check-simpleos-arm64-load-segments.shs` |
| 2026-12-21 | `d36cc5bcd21` | Qualify Linux C exact-loader snapshot lifetime with two providers | `replay-dynload-exact-lifecycle.shs` |
| 2026-12-21 | `e29e5edb6bf` | Observe Linux runner isolation without candidate execution | `check-release-pr-runner-isolation.shs` |
| 2026-12-22 | `8b72328fc57` | Scope Windows P4 link capsules through the stock guard hook | `test-windows-p4-link-capture.shs` |
| 2026-12-22 | `9455cb8b221` | Require exact GHDL receipts for RV32 NVMe service simulation | `tests/rv32-nvme-fw-in-loop-receipt-test.shs` |
| 2026-12-22 | `ac9b6487c69` | Separate trusted PR candidate content from author permission | `tests/pr-trusted-candidate-tier-test.shs` |
| 2026-12-22 | `b7f95c4affc` | check: fail desktop kernel build on push rbp; mov rbp,rsp; ud2 stubs | `check-elf-no-ud2-stubs.shs` |
| 2026-12-22 | `ead11de70b6` | fix(simpleos): make ARM64 FAT32 replacement work and test power cuts | `check-simpleos-arm64-fat32-replace-powercut.shs` |

## C files in no source list and no baseline

`runtime_d3d12_core.c` is in three lists and only lacks its baseline line. The other 54 are in no list.

| date | commit | subject | files below src/runtime/ |
|---|---|---|---|
| 2026-12-02 | `579527bc9ec` | perf(runtime): grow literal intern table on demand | `test/rt_literal_intern_sparse_selfcheck.c` |
| 2026-12-03 | `6dd0789a35b` | Add typed LLVM 23 Windows COFF emission control | `providers/llvm/coff_object.c` |
| 2026-12-03 | `957ea5bb411` | Register the typed Windows LLVM object provider for static hosts | `providers/llvm/coff_static_provider.c` |
| 2026-12-05 | `800ddcc12f9` | feat(gpu,engine2d): implement native D3D11 DirectX GPU offloading and bulk array readback | `spl_directx/spl_directx.c`, `spl_directx/spl_directx_selftest.c` |
| 2026-12-06 | `f1276a0da7f` | test(runtime): add native C channel+serial selfcheck and CI wiring | `test/rt_serial_baud_and_channel_checked_selfcheck.c` |
| 2026-12-07 | `060a7eedfa3` | perf(runtime,parse): add cross-ISA freestanding lexical SIMD provider (W8-LEX-SIMD) | `providers/vector/lexical_mask_kernels.c`, `runtime_simd_lexical.c`, `test/simd_lexical_qemu_freestanding_test.c` |
| 2026-12-07 | `2fc0dde6a48` | feat(parse): add Wave 9 AMD/portable Vulkan 1.3 hybrid lexical scanner | `providers/vulkan/lexical_vulkan_provider_v1.c` |
| 2026-12-07 | `395c245cafb` | perf(parser): add native C11 22-state lexical composition and index provider (W9-NATIVE-COMPOSE) | `providers/vector/lexical_state_compose.c` |
| 2026-12-07 | `3ee71977127` | perf(simd,riscv): add VLEN-agnostic RVV 1.0 text kernels, harden http/bitmap RVV, and add freesta... | `test/simd_rvv_qemu_freestanding_test.c` |
| 2026-12-07 | `6a4e4ed0dc2` | fix(simpleos,runtime): Batch B0-2 freestanding QEMU ABI (#749), PID1/catalog auth (#375), QEMU/re... | `test/rt_freestanding_utf8_raw_index_qemu_probe.c` |
| 2026-12-07 | `794ea1801b6` | perf(simd): W7-X86 Carbon SIMD plan/design, SSE2/AVX2 providers, Engine2D AVX-512 & dynamic RVV d... | `providers/vector/bitmap_avx2.c`, `providers/vector/bitmap_sse2.c`, `providers/vector/http_avx2.c`, `providers/vector/http_sse2.c`, `test/simd_x86_qemu_freestanding_test.c` |
| 2026-12-07 | `dde4b17dce4` | perf(parser): Wave 8 CUDA warp-lexical hybrid scanner & GB10 crossover profile | `providers/cuda/lexical_gpu_provider_v1.c` |
| 2026-12-08 | `3555a382977` | fix(simd,win): support _M_X64/MSVC AVX-512 dispatch, x86_64-v4 target, and Windows SIMD specs | `test/simd_x86_win_live_test.c` |
| 2026-12-08 | `aba8bc8708b` | feat(vulkan): pure-C zero-SDK Vulkan runtime provider and unified SFFI on release/1.0.0 | `providers/vulkan/vulkan_runtime_provider_v1.c`, `test/vulkan_runtime_provider_amd_live_test.c` |
| 2026-12-08 | `e10661882ee` | feat(parse,buildrunner): wire zero-SDK Vulkan GPU lexical provider (W9-VULKAN-AMD) and fix Window... | `providers/vulkan/gen_lexical_vulkan_spv.c`, `providers/vulkan/lexical_gpu_vulkan_provider_v1.c`, `test/lexical_vulkan_amd_live_test.c` |
| 2026-12-09 | `27815d2b318` | fix(macos,runtime,test_runner): Darwin memory headroom, streaming spool, piped stdin close, and t... | `test/process_piped_split_stdin_close_selfcheck.c`, `test/rt_memory_headroom_darwin_selfcheck.c` |
| 2026-12-09 | `6dc6c3842d9` | fix(runtime): suppress the Windows crash modal for spawned debug/CI children (A11) | `test/rt_win_crash_mode_selfcheck.c` |
| 2026-12-09 | `9a85b30d388` | fix(runtime,mir): verify array .get Option contract and box u64 enum payloads (#1104) | `test/rt_array_get_option_selfcheck.c` |
| 2026-12-09 | `fcf9b70dc5c` | fix(gpu,dxvk,linux): qualify Zero-SDK DXVK D3D11-over-Vulkan provider on Linux ARM64 | `spl_directx/spl_directx_linux_dxvk.c` |
| 2026-12-11 | `075ba26d140` | fix(check): repair the two freestanding value-registry gates | `test/freestanding_value_registry_v1_selfcheck.c` |
| 2026-12-12 | `4a523fe905a` | fix(runtime): hash and compare C dict struct keys by value | `test/rt_dict_struct_key_hash_selfcheck.c` |
| 2026-12-12 | `59960bde0d1` | test(bug): prevention specs for three verified release bugs (batch 3) | `test/rt_stdin_read_timeout_siblings_selfcheck.c` |
| 2026-12-12 | `640e4af5053` | Verify private credential staging through native write and publication | `test/credential_atomic_mode_selfcheck.c` |
| 2026-12-15 | `3fcf2398153` | fix(mir,runtime): extend Option ownership to None-init, wide resets, and transient-scope token ch... | `test/rt_option_release_local_selfcheck.c` |
| 2026-12-15 | `9f7222947cb` | fix(runtime): stop allocating a terminal-size tuple per call | `test/rt_terminal_size_selfcheck.c` |
| 2026-12-15 | `dec762aba42` | fix(runtime): rt_io_file_* contract violations raise in the native C runtime | `test/rt_io_file_contract_raise_selfcheck.c` |
| 2026-12-16 | `2c23e1e7a09` | fix(mcp): exit simple-mcp when its parent process dies (rt_getppid + parent watchdog) | `test/parent_watch_selfcheck.c` |
| 2026-12-16 | `d5403df6a99` | feat(runtime): Win32 process observation V4 provider (job object, handle pin, suspended exec proof) | `test/runtime_process_observation_v4_win32_selfcheck.c` |
| 2026-12-16 | `d9554c17490` | test(windows): add rt_process_last_child_peak_commit_kib regression and Stage-4 spec compat fixes | `test/rt_process_peak_commit_win_selfcheck.c` |
| 2026-12-18 | `820473a042e` | perf(runtime,compiler,cli): compact transient scope list, pool interp scopes, fast-reject enum ar... | `test/rt_transient_scope_compact_selfcheck.c` |
| 2026-12-18 | `ffc91cb1946` | perf(codegen,runtime): inline C-validated fast path for pinned closure capture reads | `test/rt_closure_fast_abi_safety_selfcheck.c` |
| 2026-12-19 | `73b4b9d030c` | feat(gpu,d3d12): add native D3D12 provider, SFFI, core-C runtime, and DXIL compute readback (TODO... | `runtime_d3d12_core.c`, `spl_d3d12/d3d12_processing_probe.c`, `spl_d3d12/spl_d3d12.c`, `spl_d3d12/spl_d3d12_selftest.c`, `test/d3d12_core_selfcheck.c` |
| 2026-12-19 | `c21e106ab8d` | feat(gpu,directx): implement real D3D11 fence and GPU timestamp queries (TODO 299, 300) | `test/directx_core_fence_timestamp_selfcheck.c` |
| 2026-12-20 | `7efdcd7fd4f` | fix(winit): re-present committed pixels on X11 RedrawRequested and add rt_winit dlopen bridge (#107) | `test/rt_winit_dlopen_x11_selfcheck.c` |
| 2026-12-20 | `deeffc5bf10` | feat(directx): stage 1 unified 2D/3D/GPU interfaces, D3D11 compute/3D runtime & offload parity | `providers/directx/lexical_directx_provider_v1.c` |
| 2026-12-21 | `0635aecb6c8` | fix(simpleos-freestanding): unwrap positional Ok/Err in rt_unwrap_or_trap; drop pcimgr grant work... | `test/freestanding_unwrap_positional_result_selfcheck.c` |
| 2026-12-21 | `d36cc5bcd21` | Qualify Linux C exact-loader snapshot lifetime with two providers | `test/rt_dynload_exact_lifecycle_provider_fixture.c`, `test/rt_dynload_exact_lifecycle_selfcheck.c` |
| 2026-12-22 | `cceb289f572` | Check production font shaders on physical Windows OpenCL and Direct3D | `tests/windows_font_gpu_parity_harness.c` |
| 2026-12-23 | `f0961321a0f` | fix(tracking): close rt_process_run_with_limits_no_c_owner_2026-10-25 (wave3 lane26) | `test/process_run_with_limits_selfcheck.c` |

## Next

A red verdict that stops nobody is not read. Either each list is reviewed once and the gate then stops new names, or the
gate goes. For the scripts without a caller the question is the same as in the older row: wire it or delete it.
