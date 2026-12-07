<!-- codex-design -->
# Agent Tasks: Release 1.0.0 Full-Stack Performance Recovery & Optimization (Parallel Carbon Lanes)

**Status:** Wave 0 (`PERF-W0`) frozen / 2026-11-30  
**Base Branch:** `release/1.0.0` (`0645a7eeba1`)  
**Owner Scope:** Pure-Simple linker & link pipeline, startup `mmap` & CLI/SMF startup, Cranelift/LLVM codegen & runtime core paths, raw interpreter/ExecIR/JIT hot paths, stdlib algorithms & expanded polyglot benchmark suite, and `nogc_async_mut` File/Net/Terminal/RDMA I/O.

## 1. Carbon DOD & Architecture Principles Applied

1. **Data-Oriented Design (Carbon / Sorbet):** Replace pointer-heavy hash maps (`{i64: i64}`, `{text: ...}` per-lookup allocations, 10 parallel rebuilt arrays in `IoDriver`, 1-char string allocations) with dense flat arrays indexed by integer IDs, byte-level `byte_at()` scanning, and run-sliced string construction.
2. **Modern Linker Architecture (`mold` / `wild`):** Eliminate redundant toolchain/CRT/C-source re-scans and `2*N` `nm` subprocess forks; ship/cache `libsimple_rt.a` + `simple_entry.o`; optimize pure-Simple `internal:elf` (`elf_static_link.spl`) for in-place `[u8]` relocation patching and dict-indexed symbol lookup.
3. **Zero-Copy Startup & I/O (`mmap`, `io_uring`, batched Terminal, RDMA):** Restore/wire `MappedSmf` + `SegmentMapper` (`O(sections)` RX mappings instead of `O(symbols)`), fix `MappedSmf.read_section` offset bug (`[8..16]`/`[16..24]`), fix `runtime_file_view.c` bulk fill, enable vendored `liburing` (`SPL_HAS_IO_URING`), fix `async_linux_epoll.c` O(N) scans & missing `eventfd` wakeup, batch Terminal stdout/stdin, and add `dlopen("libibverbs.so.1")` RDMA verbs provider while keeping hardware evidence strictly honest.

## 2. Categories & Honest Feasibility Matrix

| # | Category | Best-in-Class Peers | Target Axes | Feasibility |
|---|---|---|---|---|
| 1 | Compiler startup | `clang`, `rustc`, `go` | Startup, RSS | Beat/match on `--version`/`--help`/fast-path; defer 13-backend init |
| 2 | Interpreter / Loader startup | `LuaJIT`, `QuickJS`, `Bun`, `Python` | Startup, RSS | Beat `Bun`/`Node`/`Python`/`Java`; `LuaJIT`/`QuickJS` tiny C footprint noted honestly |
| 3 | Compile & Link speed | `mold`, `ld.lld`, `rustc`, `go` | Speed, RSS, Storage | Cut `phase=link` from ~20.6 s → `<100 ms`; optimize `internal:elf` in-process |
| 4 | Compiled code speed | `clang -O2`, `rustc -O2` | Speed, RSS, Size | LLVM `--opt-level=2` matches/beats Rust on startup & int loops; fix array atomic barrier, Cranelift stack spilling, `run_parallel` `<< 3` bug, and out-of-repo LLVM `__simple_main` |
| 5 | JIT speed | `Bun (JSC)`, `Node (V8)`, `Java C2` | Speed, RSS | Beat `Bun`/`Node` on numeric/recursion loops; honest limit vs HotSpot C2 speculative GC JIT on long OOP graphs |
| 6 | Raw interpreter speed | `LuaJIT -j off`, `Lua 5.4`, `QuickJS`, `CPython 3.13` | Speed, RSS | Beat `CPython 3.13` across workloads via ExecIR + dense arrays; honest limit vs hand-written ASM `LuaJIT -j off` |
| 7 | Loader vs Java | `Java 8 JRE` / `AppCDS` | Startup, RSS, Size | Already beats Java 8 (`29.8 ms` / `15.9 MiB` vs `62.1 ms` / `31.9 MiB`); improve further via `MappedSmf` + `SegmentMapper` |
| 8 | `nogc_async_mut` I/O (`file`/`net`/`term`/`rdma`) | `io_uring`, `Tokio`, `Go`, `vtebench`, `ibverbs` | Speed, RSS, Syscalls | Wire `io_uring` + batched `SosixLinuxUringFileDriver` + `IoDriver` + vectored/buffered Terminal + `dlopen` `libibverbs` RDMA (`sffi-host` unless active HCA present) |

## 3. Wave 0 Before Baselines (`Linux aarch64`, `0645a7eeba1`)

- **Java 8 JRE vs Simple SMF:** `java8_hello_default` `62.143 ms` (`31,936 KiB`) | `java8_hello_xint` `41.524 ms` (`29,716 KiB`) | `smf_hello_seed` `29.768 ms` (`15,852 KiB`).
- **Simple Stage 2 (`2026-11-06`) Compile (`hello`):** `21.68 s` (`116 ms` compile + `20,577 ms` `phase=link`), `436,188 KiB` RSS, `20,800 B` output (`rustc` `58.09 ms`, `clang` `32.81 ms`).
- **Simple LLVM (`--opt-level=2`) Native Run:** `hello` `0.588 ms` (`1,076 KiB`), `int_loop` `9.687 ms`, `fib30` `4.104 ms`, `array_sum` `8.090 ms`, `str_build` `25.537 ms` (`50,384 KiB`).
- **`SIMPLE_LINKER=internal` (`hello`):** `rc=1` (failed on Linux aarch64 before Lane A fixes).

## 4. Coordination & Disjoint File-Ownership Matrix

- **Merge Owner:** Coordinator (`release/1.0.0`).
- **Stop Guard:** Max 3 verify/fix cycles per lane, max 6 total. Never break existing functionality; revert any optimization that regresses correctness.
- **Exclusion Scope:** Zero edits to `/home/yoon/dev/simple`; zero `.spl` files under `doc/06_spec/`.

| Lane | Branch & Worktree | Exclusive Owned Files |
|---|---|---|
| **A (Linker & Link Pipeline)** | `work/perf-lane-a-linker-20261130` (`/tmp/simple-perf-lane-a`) | `src/compiler/80.driver/driver_build/native_link_receipt_v1.spl`, `src/compiler/70.backend/backend/{runtime_compiler,runtime_object_cache_posix,llvm_native_link,llvm_native_link_hosted_support,simpleos_native_guards}.spl`, `src/compiler/70.backend/linker/{mold,crt_discovery}.spl`, `src/compiler/70.backend/linker/_LinkerWrapper/native_linking.spl`, `src/compiler/70.backend/linker/elf/{elf_static_link,elf_exec_writer,synthetic_sections,image_identity}.spl`, `test/01_unit/compiler/linker/**`, `test/05_perf/compiler/linker/**` |
| **B (Startup `mmap` & CLI/SMF)** | `work/perf-lane-b-startup-mmap-20261130` (`/tmp/simple-perf-lane-b`) | `src/compiler/99.loader/loader/{smf_cache,module_loader}.spl`, `src/compiler/99.loader/{smf_segment_load,module_loader_compat}.spl`, `src/compiler/80.driver/{driver_api_interpret,driver,driver_pipeline_aop}.spl`, `src/compiler/70.backend/backend/interpreter.spl`, `src/app/cli/_CliMain/{main_and_help,args_and_os_commands}.spl`, `src/app/cli/cli_helpers.spl`, `src/app/io/_CliCommands/handler_commands.spl`, `src/runtime/runtime_file_view.c`, `test/05_perf/startup/**`, `test/01_unit/compiler/loader/**` |
| **C (Codegen & Core Runtime)** | `work/perf-lane-c-codegen-runtime-20261130` (`/tmp/simple-perf-lane-c`) | `src/compiler/70.backend/backend/cranelift_codegen_adapter.spl`, `src/compiler/70.backend/backend/_MirToLlvm/{class_def,core_codegen}.spl`, `src/compiler/80.driver/{driver_pipeline_lowering,driver_phase_gates}.spl`, `src/compiler/00.common/module_path_naming.spl`, `src/lib/nogc_sync_mut/concurrent/thread.spl`, `src/runtime/{runtime_thread,runtime_native}.c`, `test/01_unit/compiler/backend/**`, `test/01_unit/runtime/**` |
| **D (Raw Interp / ExecIR / JIT)** | `work/perf-lane-d-interp-jit-20261130` (`/tmp/simple-perf-lane-d`) | `src/compiler/10.frontend/core/interpreter/{eval,eval_calls}.spl`, `src/compiler/95.interp/{mir_interpreter,execir}.spl`, `src/compiler/70.backend/backend/jit_interpreter.spl`, `src/compiler/80.driver/driver_pipeline_execution.spl`, `test/01_unit/compiler/interp/**`, `test/05_perf/interp_jit/**` |
| **E (Stdlib & Polyglot Suite)** | `work/perf-lane-e-stdlib-bench-20261130` (`/tmp/simple-perf-lane-e`) | `src/lib/common/{algorithm_utils,string_builder}.spl`, `src/lib/common/json/{tokenizer,serializer}.spl`, `scripts/check/profile-cross-language-full-matrix.shs`, `test/05_perf/cross_language_suite/**`, `test/01_unit/lib/common/**` |
| **F (`nogc_async_mut` I/O & RDMA)** | `work/perf-lane-f-nogc-async-io-rdma-20261130` (`/tmp/simple-perf-lane-f`) | `src/lib/nogc_async_mut/io/{driver,event_loop,file,file_ops,native_driver,net_backend,net_perf,packet_io,packet_ring,platform_event,rdma,scatter_gather,tcp,buffer,dma}.spl`, `src/lib/nogc_async_mut/sosix/{file_driver,file_map,packed_blob_view,stdio}.spl`, `src/lib/nogc_async_mut/async_host/{runtime,scheduler,worker_thread}.spl`, `src/lib/nogc_async_mut/tui/terminal.spl`, `src/runtime/platform/{async_linux_uring.c,async_linux_epoll.c,async_driver.h,async_driver.c,rdma_verbs.c}`, `src/runtime/runtime_terminal.c`, `test/01_unit/lib/nogc_async_mut/**`, `test/05_perf/io/**` |

## 5. Verification Gates (Required Before Landing)

1. `SIMPLE_LIB=src <runtime> check src/compiler src/lib src/app/mcp src/app/simple_lsp_mcp`
2. `SIMPLE_LIB=src <runtime> test test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter`
3. All lane-specific unit/integration/perf `.spl` specs and C selfchecks (`gcc`/`clang`).
4. `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged`.
5. `find doc/06_spec -name '*_spec.spl' | wc -l` equals `0`.


---

## 6. Wave 1 (2026-12-05) Carbon DOD Weak-Point Expansion & 96-Item Comparison Matrix

**Base Branch:** `release/1.0.0` (`9279068b525`)  
**Consolidated Master Plan:** `doc/03_plan/compiler/perf/native_interp_jit_loader_performance_optimization_2026-12-05.md` (§§1–16)

Wave 1 expands the Carbon DOD audit across all 4 comparison axes (**96 items total**: 24 Interpreter/ExecIR, 24 Compiler/Native/JIT, 24 Loader/SMF/Startup, 24 Stdlib/Libs/Carbon) and targets 66 verified performance, memory, and storage bugs without changing public APIs or Carbon pack ABIs (`config/build/carbon_lib_packs.sdn` stays body-only / `RELINK_ONLY`):

| Wave 1 Lane | Scope & Key Carbon DOD Fixes |
|---|---|
| **C-RT (C & Rust Runtime)** | `runtime_native.c` + `compiler_rust/runtime/src/value/{dict,collections,string_builder}.rs`: O(N log N) `rt_sort`/`rt_array_sort` (direct `double` on packed `f64`), zero-box packed `f64` sort/hash, single-lookup hot `rt_array_push`/`rt_push` + OOM fix, bulk `memcpy`/direct fill in `rt_range`/`rt_slice`/`rt_array_concat`/`rt_core_zero_array_alloc`/`rt_dict_keys`/`values`/`entries`, `rt_dict_new(cap_hint)` + zero-rehash `rt_core_dict_resize` + single-probe `rt_dict_get_i64_raw`, lock-free short-string cache, single-pass UTF-8 slice, `rt_string_builder_push` `.rodata`/Rust `Vec<u8>` parity |
| **C-LIB (Stdlib Carbon DOD)** | `nogc_{sync,async}_mut/io/buffer.spl`, `common/json/{serializer,value}.spl`, `common/{algorithm_utils,text_advanced,text_bytes}.spl`, `common/math/statistics.spl`, `common/crypto/{sha256,types}.spl`, `nogc_sync_mut/src/collections/{hashmap,hashset}.spl`, `common/encoding/{utf8,toml,ini,base58}.spl`, `common/base_encoding/base64.spl`, `common/sdn/encode.spl`, `common/regex_engine/char_utils.spl`, `nogc_{sync,async}_mut/buffer/utilities.spl` |
| **C-INT-LDR (Interp, ExecIR & SMF Loader)** | `10.frontend/core/interpreter/{eval,eval_stmts,eval_access,eval_tables,_EvalOps/access_literal_assign_eval}.spl`, `95.interp/{execir,mir_interpreter,interpreter/pattern,execution/tiered_jit_manager}.spl`, `99.loader/{smf_mmap_native,segment_mapper,loader/smf_cache,loader/module_loader,loader/smf_reloc_partition,loader/smf_group_batch_load}.spl` |
| **C-CMP-LNK (Compiler Opt, Cache & Linker)** | `80.driver/cache/{shared_generation_store,package_module_index,persistent_code_cache}.spl`, `60.mir_opt/mir_opt/{dce,collection_opt_core,string_builder_opt,_Inline/driver,_Inline/policy}.spl`, `70.backend/linker/{crt_discovery,elf/elf_static_link}.spl` |

Every fix preserves checked semantics, existing unit/integration/selfcheck contracts, and Carbon pack version invariance (`sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`).

---

## 7. Wave 4 / 2026-12-07 Performance & Resource Qualification Carbon Replan

Next-step delivery and four-axis qualification (`Performance`, `Memory`, `Storage`, `Startup`) are superseded by `PERF-Q0`–`PERF-Q6` in the December 7 Carbon suite:
- **Source Proposal:** [simple_performance_and_resource_qualification_plan_2026-12-07.md](../compiler/perf/simple_performance_and_resource_qualification_plan_2026-12-07.md)
- **Carbon Review & Replan:** [simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md](../compiler/perf/simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md)
- **Carbon Architecture v1:** [simple_performance_and_resource_qualification_carbon_architecture_v1.md](../../05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md)
- **Carbon Agent Tasks (`PERF-Q0`–`PERF-Q6`):** [simple_performance_and_resource_qualification_carbon.md](simple_performance_and_resource_qualification_carbon.md)
