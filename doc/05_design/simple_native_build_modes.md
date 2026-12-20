# Simple native build modes

**Design and implementation plan · 2026-12-03 · release/1.0.0**  
Proposal for ordinary application builds, build/test runners and managed bootstrap integration. Repository baseline: c13556aec902. Proposed options and qualification targets are identified below.

## 1. Decision

Expose exactly three public presets through `--profile=dev|debug|release`. Ordinary builds default to **dev**. Reserve the existing `--mode` option for packaging (such as `one-binary`). A preset supplies defaults; individual fields remain configurable within the capabilities of the target and compiler that produces the binary.

| Default | dev | debug | release |
|---|---|---|---|
| Purpose | Fast edit, build and test | Reliable stepping and inspection | Deployment |
| Code generator | Cranelift O2 (standard) | LLVM O0 | LLVM O3 |
| Linker | **Simple internal** | **Simple internal** | **mold where qualified, otherwise a qualified external native linker** |
| Debug info | External line and inline-frame info, plus available variable locations | Full external scopes, types and variable locations | Off; external crash symbols optional |
| Spy | Selected sites, inactive until attach | Broad function coverage, inactive until attach | Compiled out |
| Trace provider | Lightweight Simple provider for Cranelift, proposed | LLVM XRay provider through Simple Spy | None by default |
| Recorder | On demand where supported | On demand; enable at launch for startup tracing | Explicit override |
| LTO | Off | Off | ThinLTO once qualified; full/off configurable |
| Output | Direct executable and uncompressed debug records | Direct executable and full debug records | Link with chosen symbol-retention policy |

LLVM O0 in debug is a design choice for predictable stepping and existing LLVM instrumentation. Cranelift O0 can be selected after it qualifies for full debugger and Spy coverage. Dev O2 can optimize away locals. DAP should report unavailable values accurately. Debug metadata, instrumentation, active recording and language safety checks are independent settings.

## 2. Measured baseline and gaps

The ARM64 report measured a small integer workload on a heavily loaded 14-core Linux host. Warm build means deleting the executable and rebuilding with a populated cache.

| Producer and build | Cold / warm build | Median execution | Executable |
|---|---:|---:|---:|
| Capsule Cranelift O0, debug, LLD | 1.364 / 1.150 s | 553.68 ms | 67.3 KB |
| Capsule Cranelift O2, debug, LLD | 1.384 / 1.235 s | 146.65 ms | 45.4 KB |
| P3B LLVM O3, debug, LLD | 14.197 / 14.494 s | 109.25 ms | 49.6 KB |
| Same P3B configuration with XRay | 15.880 / 16.032 s | 114.85 ms | 398.0 KB |

The observed Cranelift trade-off was 85 ms more warm build time for 3.78× faster execution. The LLVM pair added **348.4 KB**. The report lacks a section-level attribution and separate figures for inactive, counting and recording states. It did not measure the proposed dev configuration.

**Current blockers.** Cranelift rejects XRay. P3B's Cranelift bridge aborts on trap stubs. Capsule's internal linker works on production objects but rejects the dev debug field, and P3B internal linking hits a bounds panic. Internal ELF linking took 1.003–1.485 s on this fixture. mold was unavailable on the benchmark host. The positional Simple driver silently ignored LTO flags, while the coordinator rejected them. A release-linker change alone cannot enable LTO. [ARM64 matrix, §§4–6](https://github.com/ormastes/simple/blob/c13556aec902b61587a4b699908f2842cd542c77/doc/01_research/local/arm64_compiler_linker_perf_matrix_2026-12-03.md)

## 3. One resolver for all entry points

Extend the common driver option normalizer. The CLI, positional and coordinator native-build routes, IDE, test/build runners and bootstrap adapters pass requests into the same resolver. Resolve once per target/build. Backends declare object format, optimization, debug and instrumentation capabilities. Linkers declare accepted inputs, ABI, LTO, debug relocation and Spy-map support. Use a cached qualification keyed by target, producer, tool and plugin versions, SDK and relevant flags.

**Precedence from low to high:** preset → project profile settings → target-specific project settings → documented environment overrides → explicit CLI. Respect existing SIMPLE_LINKER as an explicit override. Reject contradictory explicit settings and unknown flags before launching workers. A proposed `--explain-profile` prints each effective choice, where it came from, the selected tool and any fallback reason. Persist the same record with the output.

Proposed SDN project configuration showing overrides; omitted fields inherit the preset:

~~~sdn
profiles:
    dev:
        opt_level: standard
        linker: internal
        spy: balanced
        debug_storage: external
    debug:
        spy: full_functions
        linker: internal
    release:
        linker: native_prefer_mold
        lto: thin
        debug_info: full
        debug_storage: external
~~~

| User intent | Proposed CLI |
|---|---|
| Ordinary dev | `simple native-build app.spl` |
| Debug profile | `simple native-build app.spl --profile=debug` |
| Dev with Spy compiled out | `simple native-build app.spl --profile=dev --spy=off` |
| External linker for one debug build | `SIMPLE_LINKER=lld simple native-build app.spl --profile=debug` |
| Deploy with external symbols | `simple native-build app.spl --profile=release --debug-info=full --debug-storage=external` |

Expose backend, optimization, linker, LTO, debug detail/storage, symbol retention, Spy provider and include/exclude filters, recorder linkage and activation. An override that the target cannot honor fails with the requested capability and a working alternative. Record instrumented release products as separate variants. Preserve legacy `prod` and `--release` as release selectors. Preserve `-g` / `--debug` as requests for debug info. Explicit `--xray` retains its provider-specific contract. The new balanced Spy setting may use a qualified Simple provider.

## 4. Linker routing and native-level LTO

**Dev and debug.** Select the internal Simple linker and require its identity in CI receipts. Until an individual target qualifies, retain its current working pipeline and report the actual configuration. On a qualified target, surface internal-link failures and allow an explicit external override. A fallback build cannot qualify internal linking.

**Release.** Choose for the emitted target and ABI. Prefer mold where it passes real input, runtime, SDK and LTO probes. Automatic fallback preserves the requested LTO level. An explicit mold request fails visibly if missing. During migration record existing non-LTO releases as effective LTO off. Once ThinLTO is the default on a target, an unsatisfied request fails with an explicit off override available.

| Target | External candidates | What must pass |
|---|---|---|
| Linux ELF | mold, then ld.lld or qualified system ld | LLVM bitcode/plugin match, archives, CRT, shared libraries |
| BSD ELF | mold where target-qualified, otherwise platform LLD/system linker | Target CRT, ABI and load test |
| macOS Mach-O | Apple linker or qualified ld64.lld | SDK, deployment target, signing and debug mapping |
| Windows MSVC | lld-link or qualified link.exe | Actual LLVM bitcode path, imports, PDB and unwind |
| Windows GNU | Target MinGW LLVM or GNU linker | CRT, import libraries and compatible LTO plugin |
| SimpleOS / bare metal | Board/ABI-qualified external cross linker | Linker scripts, memory layout, entry point and target boot |

**Promotion rule.** Keep the external release default until Simple linking demonstrates native-level LTO on the specific target. First connect driver bitcode emission, IR-bearing archives, cross-module optimization, native object mixing, exports and cache invalidation. Prove optimization occurred with an import/optimization record or disassembly from a two-module fixture and a negative LTO-off control. Compare internal and native candidates with identical inputs, backend version and settings. Exercise ThinLTO and full LTO independently. A delegated external link must identify the actual final linker in its receipt.

Proposed initial parity gates: median final-link time within 10% of the qualified native linker, peak build RSS within 15%, executable size and median runtime within 5%, plus correct target execution and ABI/debug/unwind behavior. Measure a small application and a compiler-sized link with fresh and warm LTO caches. Only promote the target/LTO combination that passes. [Clang ThinLTO model](https://clang.llvm.org/docs/ThinLTO.html)

## 5. Lightweight Spy and debug output without a strip pass

1. **Attribute bytes first.** Compare identical Spy-off/on configurations. Use section sizes and a linker map to separate recorder archive members, code, sleds, semantic rows, symbols, DWARF and alignment. Vary the physical site count to distinguish fixed and per-site costs. Report executable, external symbols, recorder and combined installation size. Zero-fill memory belongs in the memory budget.
2. **Reuse existing implementation.** Simple's native ARM64 path has sleds, a trampoline, a section associated with code and patcher tests. Add a Cranelift emission adapter that reuses the qualified runtime and validates its calling convention, live register preservation, unwinding and image lifetime. Keep the LLVM adapter. Qualify trace export and binary-format compatibility separately. [ARM64 gate](https://github.com/ormastes/simple/blob/c13556aec902b61587a4b699908f2842cd542c77/scripts/check/check-xray-native-aarch64-e2e.shs) · [LLVM XRay](https://llvm.org/docs/XRay.html)
3. **Keep patching data resident.** Retain surviving site addresses, event kinds and image registration. Move rich names, paths, types and decode dictionaries to build-ID-matched external data where supported. Existing LLVM semantic rows carry linkage and owner strings used for validation. Version any compact replacement and retain collision detection across folding, shared images and reloads. [Semantic-row contract](https://github.com/ormastes/simple/blob/c13556aec902b61587a4b699908f2842cd542c77/doc/04_architecture/compiler/xray/llvm_semantic_rows_v1.md)
4. **Choose coverage and recording independently.** Balanced dev covers explicitly selected sites, application entry points and task boundaries. Skip trivial generated helpers by default. Debug covers surviving eligible functions. Emit inline-frame information for inlined functions. Keep recorder and exporters in a shared component loaded on attach where available. Embedded users may choose a small static sink. Missing recorder leaves the app runnable and attach reports the missing component.
5. **Write symbols directly to their destination.** Emit per-module line, type and location records alongside machine code. Use final linker addresses and section-GC decisions for the debugger index. Prefer split DWARF on qualified ELF targets, linker-emitted PDB where supported, and retained objects plus a debug map for local LLDB on macOS. Generate portable dSYMs as an explicit packaging step when needed. Keep unwind and loader-required symbols in the image. Validate build ID before consuming external symbols. Default dev/debug perform no post-link strip or symbol compression.

## 6. Incrementality, bootstrap and delivery sequence

Cache codegen by target/ABI, backend/version, optimization, emitted Spy policy and debug-emission settings. Key final links by object/archive hashes, linker/toolchain identity, LTO, symbol retention and sidecar format. Runtime attach and filter changes need no rebuild. Publish the executable, sidecar index and receipt as a consistent generation. Retain any object referenced by a debug map while that generation is usable.

| Stage | Work | Exit evidence |
|---|---|---|
| 1. Normalize | Add canonical presets, overrides and legacy translations to common driver and both CLI parsers. Expose effective settings. | Equivalent routes resolve identically; unknown LTO flags fail on both |
| 2. Repair internal debug links | Fix P3B bounds panic, debug-field handling, archives, relocations, unwind, trace-section retention and debug address maps. | Real LLVM and Cranelift builds link internally, run and stop at source breakpoints |
| 3. Qualify dev Spy | Supply real Cranelift bridge and site emission, recorder registration, filtering and detach. | ARM64 in-process tracing, source-symbol correlation and instrumented-off identity tests |
| 4. Qualify external release | Probe native candidates, carry bitcode through native-build, record effective LTO and verify target execution. | mold or native fallback has cross-module optimization evidence |
| 5. Enable defaults by target | Update help, build guide, IDE presets, runner receipts, package manifests and CI. Version cache namespaces. | Functional and performance gates below pass on that target |
| 6. Promote internal release separately | Compare qualified Simple LTO against the established native baseline. | Per-target parity decision recorded; native override remains available |

**Bootstrap.** Preserve the current P3 host-qualification recipe through explicit settings. P4a's LLVM debug/XRay product maps to debug after parity checks; P4b maps to release. Managed builds must keep their phase-specific product selection, composition and isolated receipts. An ordinary application's dev default must not silently change which compiler builds the next stage. Reuse the existing variant keys rather than indexing artifacts by the three profile names alone. [Build guide](https://github.com/ormastes/simple/blob/c13556aec902b61587a4b699908f2842cd542c77/doc/07_guide/compiler/build.md) · [Common driver options](https://github.com/ormastes/simple/blob/c13556aec902b61587a4b699908f2842cd542c77/src/compiler/00.common/driver_compile_options.spl) · [Focused CLI parser](https://github.com/ormastes/simple/blob/c13556aec902b61587a4b699908f2842cd542c77/src/app/cli/bootstrap_focused_native_build_args.spl)

## 7. SSpec acceptance and performance verification

| Scenario | Required observable result |
|---|---|
| Omit profile on an admitted target | Runnable Cranelift O2 dev binary, internal linker receipt, external symbols, balanced Spy dormant |
| Select debug and inspect a live local across a shared-library boundary | Source breakpoint, expected local and unwound frames resolve against the correct image symbols |
| Inspect a local removed by optimization | Dev shows unavailable at that PC; O0 debug fixture exposes the live value |
| Attach/detach while workers run | Selected entry/exit events arrive only during capture; program result stays correct; unloading an image cannot leave a stale mapping |
| Disable Spy explicitly | Equivalent deterministic off builds pass existing byte/section/symbol identity checks. Keep a separate test for the newly instrumented dev default |
| Request release with unavailable mold | Auto selects a qualified external fallback with the requested LTO; explicit mold request fails |
| Supply unsupported LTO or debug settings | CLI routes agree, fail before expensive compilation and suggest a supported setting |
| Change linker, Spy sites or debug storage | Cache invalidation follows actual affected stages; executable and sidecar match; stale sidecar rejected |
| Edit one module and rebuild | Unchanged debug/code records reused; process trace shows zero post-link strip invocations |
| Build P3/P4 and cross-compile | Admitted phase recipe preserved, target selects linker, profile-specific artifacts stay isolated |

Start on idle ARM64 Linux. Repeat on x86-64 Linux and qualify other formats per target. Benchmark empty main, Hello World with prebuilt libraries, the ARM64 matrix workload, a multi-module app and compiler bootstrap. Record clean build, unchanged no-op, warm relink and one-file edit separately. Capture p50/p95, compiler startup, codegen, debug emission, link, execution, RSS, byte breakdown and event rate. Alternate paired runs, retain raw samples and tool identities. Test Spy compiled out, armed/inactive, active counting and active recording with the same backend and symbols.

**Proposed budgets for the small ARM64 fixture:** balanced Spy adds at most 10 KiB to the executable against the same external-debug build with Spy off, at most 5% to warm build time, and at most 1% to median inactive runtime. Report recording cost by sink and events per second. Track 500 ms p50 warm Hello World with prebuilt libraries as a separate end-to-end target. Current single-module internal link time alone exceeds that budget. Profile internal linking and P3B startup separately before switching a fast-development default.

**First delivery milestone:** a Cranelift O2 executable that links with Simple, stops at a source breakpoint using its external metadata and produces no strip subprocess. Enable the balanced dev preset after the same artifact also passes attach/detach and overhead tests.
