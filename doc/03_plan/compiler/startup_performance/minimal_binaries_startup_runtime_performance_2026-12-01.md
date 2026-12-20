# Simple — Minimal binaries, fast startup, low runtime memory and measured execution performance

**Consolidated architecture, detailed design, benchmark specification and implementation plan**  
**Date:** 2026-12-01 (Asia/Seoul)  
**Branch:** `release/1.0.0`  
**Status:** Final consolidated proposal; implementation and performance qualification remain separate deliverables.

**Reading map:** [Minimal fixtures](#3-mandatory-minimal-application-fixtures) · [Size](#5-binary-and-deployment-size-specification) · [Startup](#6-startup-timing-specification) · [Running memory](#7-running-memory-the-required-meaning-of-running-size) · [Algorithms](#8-common-algorithm-benchmark-suite) · [JIT and loader](#9-jit-loader-and-steady-work-qualification) · [Architecture](#10-shared-architecture-and-mdsoc-ownership) · [UI](#14-canonical-tuigui-profiles-and-ui-measurements) · [Platforms](#15-platform-and-cpu-qualification) · [Gates](#18-acceptance-gates-and-engineering-budgets) · [Roadmap](#19-implementation-roadmap-and-experiment-order)

## Document control and evidence boundary

This document incorporates and extends *Simple — Minimal binaries, fast startup and composable UI profiles*. It adds mandatory empty-main, Hello World, argument-consumption and argument-greeting fixtures; precise binary/deployment-size accounting; startup milestones; runtime-memory accounting; common algorithm benchmarks; and an incremental implementation and qualification plan.

The targeted repository inspection used commit **`e1d41e417710e7b370e3542695cb07029af87717`**, whose root tree is **`f54d6fe76e8d4cbff2eb308518ec8d4a5849c15d`**. The commit is dated **2026-12-01 14:11:14 KST** and merges native Windows Hello build-profiling work. The earlier supplied inventory identity, `4104b2431efc672e14abb4da0dc0c21a932aa22b`, is a tree identity from the preceding proposal, not the commit used for this update. The branch can advance after this inspection. [R1]

Evidence classes used throughout:

| Label | Meaning |
|---|---|
| **Inspected source** | The file or implementation was retrieved at the pinned commit. This does not establish that the shipped binary uses it. |
| **Recorded result** | A repository report describes an earlier run. Its provenance, machine, sample count and execution mode constrain its interpretation. |
| **Carried-forward inventory** | Evidence supplied in the preceding proposal, retained for continuity; not every source was inspected again. |
| **Proposed** | A design, metric, target, fixture or implementation change in this document. |
| **Qualified** | Reserved for a future target-specific result with correct output, artifact provenance, measurements and reproducible receipts. |

The original December 1 proposal did not build or benchmark a release executable or change an accepted ADR. The dated diagnostic evidence in Section 8.7 is subsequent measured work, not current release qualification. All budgets below remain proposals, and no universal claim that Simple beats another runtime is made.

## 1. Executive decisions

Optimize four independent outcomes together:

1. **Deployment size:** the executable plus its actual required runtime, libraries and assets.
2. **Startup:** launch to application entry where observable, complete useful output/frame, and process completion.
3. **Running memory:** precisely named resident, proportional, private, committed and peak quantities, plus heap/stack/code-cache attribution where available.
4. **Execution performance:** first operation, sustained throughput, latency distribution and scaling for useful algorithms.

Keep one Simple CLI, one Simple TUI and one Simple GUI. Tiny TUI and Tiny GUI remain restricted import and capability profiles of the canonical frameworks, with compatible semantic types and selected implementations. Use the existing Stage-0 classifier, `StartupLaunchPlan`, launch metadata, runtime/provider closure, native entry machinery, pure-Simple linker, SMF mapper, SimpleOS loader and Tiny UI work.

The next optimization cycle starts with the smallest applications. Measure **empty main → Hello World → consume an argument → print a greeting using that argument**. Each additional capability must have an explainable retained closure, initialization cost and memory effect. Then extend to algorithms and UI; a successful Hello World result alone cannot establish good container, text, allocation, code-generation or rendering performance.

The main implementation decisions are:

- Fix measurement validity before accepting new speed or memory claims.
- Reuse current harnesses, admission rules and receipts; give them one shared measurement contract.
- Use demand-selected static essentials and explicit on-demand/resident providers.
- Share reachability, target facts, symbol identity, layout decisions and receipts through existing compiler/linker owners.
- Keep heavy optimization and detailed attribution in release-optimized, diagnostic or CI lanes. Ordinary builds retain inexpensive correctness and incremental closure checks.
- Preserve ABI, initialization semantics, robustness, instrumentation contracts and platform security features.
- Qualify each CPU/OS/runtime mode independently. Unsupported targets are visible in the matrix.

## 2. Updated repository audit: reuse and concrete gaps

### 2.1 Newly inspected benchmark and optimization owners

| Existing owner | Observed evidence | Required extension or correction |
|---|---|---|
| `scripts/check/check-startup-size-performance-audit.shs` | C/assembly/Simple Hello and TUI fixtures, section/file-size reporting, loaded-library checks and normalized evidence adapters | Its timing path includes a shell and external wall-clock commands. A missing-tool path emits numeric zeros. Replace these with direct execution, monotonic timing and explicit unavailable status before qualifying microsecond/millisecond launches. [R2] |
| `scripts/check/check-startup-perf-budget.shs` | Six startup/compile routes, immutable receipts, executable identity, explicit unavailable RSS, detector self-tests | Uses seven observations; its reported p95 is the sample maximum. The fresh-path lane copies a source file during timing. Preserve it as a source/path-cache experiment, separate from true cold-artifact startup. [R3] |
| `scripts/check/check-cross-language-perf.shs` | Self-hosted admission, source/native/SMF comparisons, Hello, recursion, in-process work, worker/fanout fixtures and checksum checks | Reuse its admission and fixtures. Split process startup, runtime warmup, algorithm kernels, library outcomes and build cost into separately interpretable rows. [R4] |
| `scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs` | Eight workloads, digest/status fields, peak-working-set/max-RSS collection, temporary-storage accounting, JIT demotion checks | Repeated fresh processes are not a warm JIT. Validate output bytes without trimming line endings; preserve memory API failures instead of clamping them to a positive number. Identify OS-cold state explicitly. [R5] |
| `src/app/compiler_perf/minimal_native_compile_perf.spl` | Provenance, measured-artifact and performance-admission logic | Reuse the receipt/admission design. Compiler resource consumption stays in build rows; it is not application runtime memory. [R6] |
| `src/compiler/70.backend/linker/elf/section_gc.spl` | Relocation-graph section GC with a flat mark/worklist design and conditional unwind-related retention | Integrate actual closure evidence and cross-format parity around this owner; do not implement a second ELF reachability engine. [R7] |
| `src/compiler/70.backend/backend/native/layout_solver.spl` | Startup/first-frame/steady/cold grouping and hotness-based ordering | Replace fixed 4096-byte policy with target-aware layout facts; replace quadratic sorting where relevant; use actual emitted sizes. Its main solve path does not call the separate page-packing helper, so comments are not proof of applied packing. [R8] |
| `scripts/bootstrap/stage3-native-host-link-policy.sdn` | `dynlib-plus-static-primitives` linkage and separate shard/file compilation-granularity fields | Preserve the user's library-based Phase 3/4 direction. Audit effective policy and receipts before reconciling older granularity descriptions. Link composition and compilation units are separate concerns. [R9] |

The layout-solver observations are source findings, not proof that this solver currently dominates link time or controls every final image. Trace invocation and inspect emitted layout before selecting a fix. In particular, optimizing a dormant helper cannot improve product startup.

### 2.2 Interpretation of existing reports

The recorded interpreter/JIT comparison contains empty and Hello workloads, but identifies its Simple rows as diagnostic seed execution and uses only three measured rounds. It is useful for reproducing workloads and finding hypotheses. It is not a qualification of the current pure-Simple release JIT across platforms. The broader compiler/interpreter report likewise identifies different provenance for native and interpreter rows. Preserve these distinctions instead of relabeling old rows. [R10] [R11]

The earlier startup/compile harness audit already advocates exact tool identity, executable-output validation and explicit unavailable Simple results when no admitted compiler is present. Apply that discipline to the new startup and memory matrix. [R12]

### 2.3 Carried-forward implementation inventory

Retain and verify the preceding proposal's integration points:

| Area | Existing integration point | Next proof required |
|---|---|---|
| Hosted startup | `src/runtime/startup/{linux,macos,windows,freebsd}` and common CRT | Which entry object and initialization path are in each actual executable? |
| Stage-0 invocation | `src/app/startup/stage0/classifier.spl`; `src/app/cli/entry_args.spl` | Does raw invocation reach classification without hidden array/string allocation? |
| Launch planning | `src/app/startup/{launch_metadata,startup_planner,segment_load_plan,option_router,receipt}` | Does each route load only its demanded provider and preserve canonical command semantics? |
| Runtime providers | Existing runtime optional-provider architecture and implementation contracts | Which symbols, initializers and normal dynamic imports retain or activate each provider? |
| TUI/Tiny | `src/lib/nogc_sync_mut/tui` and `src/lib/nogc_sync_mut/tiny` | Can restricted apps use canonical semantics without broad widget/GUI imports? |
| GUI/Engine2D | Existing child-index, CSS-bucket, clipping, memoization and paint work | Does the actual first useful frame avoid unnecessary font/renderer/backend initialization? |
| SimpleOS | Kernel loader, VFS, app registry, SMF/dylib registry and executable cache | Is the selected path real file mapping, buffered loading, or resident binding? |
| Freestanding | Existing `crt0_*.S`, board startup and noalloc families | Is one entry owner selected, and is the emitted closure free of unintended hosted services? |

The runtime-provider architecture itself distinguishes design contracts from source activation. Treat a permit, declaration, provider slot or “dev-done” document as evidence to inspect, not as runtime activation proof. [R13]

## 3. Mandatory minimal application fixtures

### 3.1 Exact contracts

These are semantic fixture specifications, not new language syntax. Implement them with the current supported Simple APIs and matching reference-language APIs.

| ID | Fixture | Invocation and success contract | What it isolates |
|---|---|---|---|
| **M00** | Empty main | Normal language application entry; return success; stdout and stderr contain zero bytes; no application access to args, clocks, files or timers | Baseline executable closure, required runtime/CRT initialization and process lifetime |
| **M10** | Hello World | No application arguments; write exactly `Hello World\n` to stdout, then return success | Ordinary output API, constant text and selected IO closure |
| **M20** | Consume one argument | Require one application argument; examine the argument, validate it against a runtime contract, return success or a defined failure; no success output | Argument access and parsing without output |
| **M30** | Argument greeting | One argument `NAME`; write exactly `Hello ` + UTF-8(NAME) + `\n`; return success | Real argv consumption, text handling and output together |

The primary M20 case passes `World` and requires an exact match; a different value must fail. M30 accepts arbitrary well-formed text within the declared input limit. With `World`, M30 produces the same 12 bytes as M10. With `Korea`, `안녕` or an empty argument, its output must change correctly. This prevents a constant-output implementation from pretending to exercise argv.

Define argument count at the **application** boundary: exclude executable name, runtime flags and source/module filename. The harness adapter supplies the correct argument vector for native, source, SMF and packaged-runtime modes. These fixtures do not parse general options. A leading hyphen in M30's single positional argument is ordinary data; production CLI option parsing is a separate fixture.

Missing or excess arguments produce a fixed UTF-8 usage line on stderr and exit code 2. M20's mismatch exits with code 3 and a fixed diagnostic. The fixture manifest owns the exact error bytes. Error cases are correctness tests and separate latency rows when measured.

### 3.2 Output and encoding rules

For the portable byte-equivalent lane, M10 emits **12 bytes**, with LF and no BOM. M30 uses the same encoding/newline contract. Use an ordinary supported output API configured to satisfy that contract. If a platform's default text API produces CRLF or another console-specific representation, publish an additional **default-text-API** row rather than silently normalizing bytes in the harness.

The child must handle partial writes or use an API that does so, and finish any required flush before successful termination. A write failure must not be reported as successful Hello output. The controller captures stdout and stderr independently and validates the complete byte sequences and exit status.

M00 has no first-output event: first-byte and useful-output fields are **not applicable**, not zero. Empty source text is acceptable only for a source-runtime lane whose normal entry semantics are defined; it must not be described as the same native empty-main artifact.

### 3.3 Diagnostic companion fixtures

| Companion | Purpose | Reporting restriction |
|---|---|---|
| `M10-leaf-output` | Narrow byte-output primitive with the same greeting | Compare with ordinary M10 to expose import/formatting overhead; do not use it as the only public Hello result |
| `M30-borrowed-argv` | Borrowed argument view and bounded output buffers where supported | Separate from an owning-string application API; preserve exact semantics |
| `M00-entry-marked` | Emit an entry marker through a dedicated instrumentation channel | Diagnostic executable; its size and timing are not those of untouched M00 |
| `Mxx-held` | Wait on an inherited synchronization primitive after a declared state for memory inspection | Different executable/closure; do not insert a sleep into M00 and call its RSS “empty-main RSS” |
| `M30-many-args` | Bounded argument traversal with counts 0/1/8/64 and larger supported cases | Parser-scaling experiment, not the single-argument greeting baseline |
| `M30-long-arg` | Increasing valid argument lengths | Report bytes/code units, platform limit and allocation behavior; do not exceed OS limits and label rejection as slowness |

Use correctness cases for spaces, empty quotes, Korean, supplementary Unicode characters, combining marks, long executable paths and platform quoting. POSIX invalid byte sequences and Windows unpaired surrogates need explicit native-ABI policy tests; they are outside the portable valid-UTF-8 comparison.

### 3.4 One artifact per size fixture

Compile M00, M10, M20 and M30 independently. A single benchmark executable containing all fixtures retains shared registration, timing and dispatch machinery and cannot establish each minimal closure.

A separate multi-workload executable is acceptable for sustained algorithm measurements, but identify it as such and report its own size. Each minimal fixture uses ordinary documented build settings; no optimizer special case may recognize the benchmark name, literal greeting or known checksum.

Report deltas such as `M10 − M00` and `M30 − M10` for size and timing. These are diagnostic comparisons, not exact causal costs: closure, alignment, initialization and code layout can interact.

## 4. Execution modes and fair reference comparisons

### 4.1 Required Simple lanes

| Lane | What runs | Evidence required |
|---|---|---|
| Native AOT default release | The emitted app executable directly | Compiler provenance, codegen backend, linker identity, target, flags, entry and imports |
| Native AOT release-small | Same semantics with the selected size policy | Same evidence plus optimization policy and build-cost delta |
| Native static composition | Statically closed application-owned capability set | Required OS ABI dependencies still disclosed |
| Native shared composition | Small app plus required/on-demand providers | Total deployment closure and loaded-before-ready set |
| Source interpreter | Admitted Simple runtime with explicit interpreter mode | No fallback or seed relabeling |
| Source JIT | Admitted Simple runtime with explicit JIT mode | Actual compiled-code execution, tier/promotion evidence and fallback status |
| Prebuilt SMF/loader | Existing compiled artifact through admitted loader | Artifact identity, mapping/read mechanism, relocation/init and provider receipts |
| Diagnostic seed | Rust/bootstrap/other seed if useful for investigation | Permanently separate comparison category |
| SimpleOS / bare metal | Real guest or board artifact | Target loader/boot receipts; no host executable substitution |

Cold source-JIT launch and warm in-process JIT execution answer different questions. A `--jit` flag or “native-ready” declaration alone does not establish that the timed kernel actually executed generated machine code. Corroborate with the existing execution receipts or a separate diagnostic trace.

### 4.2 Reference matrix

Use **C/Clang or another admitted native C toolchain** as a platform floor/reference, **Rust and Go** as application-language references, and **Bun** as the JIT/runtime comparator where supported. A minimal assembly executable is a diagnostic lower-bound example with its ABI/security/runtime limitations stated. It is not a feature-equivalent language runtime.

Bun's current documentation distinguishes source execution, packaged executables that include its runtime, optional bytecode precompilation and experimental machine-code AOT. Include separate rows for each verified mode; query the installed pinned version before invoking optional flags. A packaged JIT executable is not equivalent to native AOT merely because it is an executable file. [E1] [E2]

| Comparator lane | Relevant comparison |
|---|---|
| C/Rust/Go native release | Minimal app size, launch, memory and algorithms on the same OS/CPU |
| Bun source execution | Source-runtime launch and short-task completion |
| Bun packaged JIT | Standalone distribution and runtime startup |
| Bun packaged bytecode | Preprocessed-artifact startup versus Simple prebuilt artifact modes |
| Bun experimental AOT, where supported | Separate AOT result with compatibility/build limitations disclosed |
| Optional JVM/HotSpot | Persistent warmup/tiering and loader/runtime optimization research; include full runtime costs |

Do not compare a tiny `.js`, `.spl`, `.class` or `.smf` file against a standalone executable while omitting its runtime. Do not include a compiler executable in an AOT application's runtime closure unless the deployed app actually needs it.

Bun's documented standalone target set covers x64 and arm64 combinations on Linux, Windows and macOS, with Linux libc variants. This does not establish a Bun baseline for 32-bit, RISC-V, BSD, SimpleOS or firmware. Report “comparator unavailable” on unsupported rows; use native references and Simple's own prior baseline there. Experimental AOT has its own support limits. [E1] [E2]

## 5. Binary and deployment size specification

### 5.1 Required size fields

| Field | Meaning |
|---|---|
| `artifact_file_bytes` | Exact executable/SMF/script byte length for the row |
| `artifact_allocated_disk_bytes` | Filesystem allocation if measured; compression, sparse files and deduplication recorded |
| `unsigned_stripped_bytes` | Optional construction-stage artifact, with strip/sign policy identified |
| `deployed_signed_bytes` | Actual shipped executable including required signatures/metadata |
| `text_bytes / rodata_bytes / initialized_data_bytes` | Allocated-section payloads using format-aware classification |
| `bss_virtual_bytes` | Zero-initialized memory reservation; not equivalent file payload |
| `reloc_import_unwind_tls_bytes` | Attribution categories where the format permits nonoverlapping accounting |
| `required_app_dependency_bytes` | Application-owned mandatory libraries/providers/assets, counted once per identity |
| `optional_installed_bytes` | Installed but not necessary for the fixture's declared capability set |
| `runtime_install_bytes` | Required runtime for source/bytecode/SMF modes |
| `debug_symbol_bytes` | Separate debug symbols and source maps |
| `package_download_bytes` | Compressed distribution size; separate from installed and resident size |
| `runtime_written_bytes / residual_cache_bytes` | Persistent or temporary runtime output; benchmark receipts excluded |

Section totals need not equal file length: headers, alignment, signature blocks and nonallocated sections account for the difference. ELF section GC is distinct from memory GC. PE image size is an address-space/layout quantity, not measured working-set RAM. Record both per-slice and complete universal-binary size where relevant.

### 5.2 Deployment closure accounting

Define the application-owned mandatory deployment set as:

`D_required = unique identities of app + required runtime + required providers + essential assets`.

Sum each identity once. List OS-provided dependencies and versions separately, with the explicit OS baseline under which they are available. Include nonstandard “system” packages that the product installer must install.

Publish two useful distribution views:

- **Fresh installation:** all application-owned bytes required on the declared base OS.
- **Incremental installation:** additional bytes when an identified compatible shared runtime/provider generation already exists.

For 1, 4 and 16 distinct applications, report the union of their required artifacts. For repeated instances of the same executable, count its installed bytes once. A small launcher plus mandatory large DLLs can improve incremental distribution but does not automatically reduce fresh-install size.

An optional provider becomes required for any fixture that uses its capability. Classification depends on the fixture's semantic contract, not on the filename or installer folder.

### 5.3 Attribution and retained reasons

For every retained module, symbol group, asset and provider, expose a compact reason chain:

`entry → referenced API → runtime feature → archive/object/section → initializer/import/asset`.

Report the largest retained contributors and the first unexpected dependency edge. Use existing compiler/linker/runtime metadata. Avoid requiring expensive whole-program attribution in ordinary development builds; cache summaries and generate detailed reports in diagnostic/release qualification lanes.

## 6. Startup timing specification

### 6.1 Milestones and observable scope

| Timestamp or duration | Definition |
|---|---|
| `t_launch` | Controller timestamp immediately before direct process creation |
| `t_main` | Optional marker or trace explicitly tied to the verified application-main symbol |
| `t_process_exec` | Optional OS process/exec-start event; distinct from arrival at main |
| `t_first_byte` | Controller observes the first stdout byte |
| `t_useful_output` | Controller has received the complete expected output |
| `t_ready` | Application can perform the declared useful interaction |
| `t_exit` | Controller observes process termination |
| `T_complete` | `t_exit − t_launch`; full invocation lifecycle |
| `T_output` | `t_useful_output − t_launch`; required for Hello/argument greeting |
| `T_feature_first_use` | First request for an optional capability to its completed useful result |
| `T_first_useful_frame` | External launch to semantically useful UI frame/presentation event |

Do not label `T_complete` as “time to main.” A process-created or exec-start event does not establish main entry; leave `t_main` unavailable without a verified symbol/marker observation. Pipe delivery and controller scheduling are included in observer-based output latency. EOF can arrive after the expected bytes; retain output completion and process termination separately.

For UI, a render submission is not proof that a frame was presented. Use the strongest available presentation/interaction marker and label approximations. A blank window or nonfunctional placeholder cannot satisfy useful readiness.

### 6.2 Direct-launch controller

The measurement core should be an existing process/performance owner extended with narrow native OS adapters. Use a monotonic high-resolution clock, direct executable launch, explicit argv/environment/working directory, inherited pipes, asynchronous draining of both output streams, and exact exit status.

Construct commands and resolve artifacts before timing. Never include shell startup, Git/SCV synchronization, builds, package lookup, digest computation, fixture copying or report formatting in the direct-app row. A user-facing route that intentionally includes these operations gets its own end-to-end row.

Hyperfine is useful as an independent full-command timing check. Pin its version and explicitly select direct/no-shell execution; use the dedicated controller for first-byte and complete-output timestamps. Repeated process warmups do not preserve a JIT's in-process code heap. [E3]

Do not use external `date` calls as the clock around tiny programs. Wall clocks can jump, command invocation adds overhead, and printed decimal precision does not establish timer resolution or measurement accuracy.

### 6.3 Cache-state matrix

| State | Required description |
|---|---|
| Fresh process, warm artifact cache | New PID; documented preparation; OS/file pages likely resident |
| Fresh process, controlled cold artifact state | Reboot, validated VM snapshot or explicit isolated storage/cache procedure; host-cache limits disclosed |
| Fresh process, uncontrolled first run | First observation with unknown cache state; never renamed “cold” |
| Warm process | Same runtime process after declared work and observed warmup behavior |
| Persistent artifact cache absent/present | Source cache, bytecode, compiled SMF and JIT/AOT cache state recorded independently |
| Provider not yet loaded / already loaded | Same-process capability state; separate first-use and repeat-use rows |

A new filename is not proof of cold data pages. Copying a fixture can warm its contents and changes path-based caching. Snapshot restoration may leave host or storage-controller caches warm. Describe the achieved state without implying more control than exists.

Compute/verify artifact digests before the cold-state reset or after measurement; hashing a complete binary just before a “cold” launch can warm it. Keep security scanning and normal OS protections in the product configuration; record their policy and repeatability instead of attributing all Windows delay to the operating system.

### 6.4 Experimental design

Proposed default schedule:

| Lane | Sample policy | Permitted conclusion |
|---|---|---|
| Smoke | A few runs, exact output and structural checks | Correctness, harness operation, gross regression |
| Central-tendency qualification | At least 30 independent fresh-process runs, increased as uncertainty requires | Median and comparison interval |
| Routine startup comparison | Typically 100 or more independent runs on a controlled host | Better dispersion and tentative p95 estimates |
| Tail qualification | Declared precision policy; commonly 1,000+ runs for p99 | Tail estimate with uncertainty and sample count |
| Cold qualification | Independently prepared cold states with a declared cost/sample budget | Cold-state distribution within that procedure |
| Persistent algorithms | Multiple independent processes, each retaining a per-iteration series | Warmup and sustained behavior, with process-level replication |

Randomize or interleave A/B order within state-compatible blocks. Do not run two competitors concurrently unless concurrency is the workload. Record machine load, CPU/core policy, governor/power mode, SMT, thermals, storage, OS build, mitigations and virtualization.

Keep raw observations, median, dispersion and comparison confidence intervals. Do not treat iterations within one process as independent process replicates. Report seven-run p95 as a descriptive sample statistic if retained for compatibility, not a reliable production tail.

Keep slow observations unless a predeclared invalid-run condition applies. Correctness failures, timeouts and missing measurements are statuses, not values to average. Perform clean timing and detailed tracing/memory profiling in separate runs.

## 7. Running memory: the required meaning of “running size”

### 7.1 Do not collapse different memory quantities

| Platform | Required reported metric names | Important distinction |
|---|---|---|
| Linux | Current RSS, PSS, private clean/dirty resident pages, peak RSS, virtual size | PSS apportions shared resident pages; RSS counts them for each process |
| Windows | Working set, peak working set, private working set where supported, private commit | Private commit is not private resident RAM |
| macOS | Resident memory and physical footprint, each with its API/source | Footprint and resident size are different accounting quantities |
| FreeBSD/BSD | Native current/peak resident metrics and any available mapping attribution | Validate each OS's API, units and accounting separately |
| SimpleOS with VM | Mapped and resident shared/private pages, heap/stack/code-cache allocation and service attribution | Record only implemented guest counters |
| No-MMU SimpleOS/freestanding | Flash image, initialized RAM, BSS, reserved stack/heap, measured stack/heap high-water | These are image/capacity measurements, not desktop RSS/PSS |

Linux documents the proportional and private-page accounting exposed by `smaps`/`smaps_rollup`. Microsoft documents working-set and private-commit fields separately, including private working set in supported `PROCESS_MEMORY_COUNTERS_EX2` implementations. The collector must preserve these distinctions. [E4] [E5]

Normalize values to bytes internally while retaining the original unit and collector version. FreeBSD documents `ru_maxrss` in kilobytes; do not generalize that unit to every Unix API. [E6]

A current Bun-specific caution reinforces the need for explicit names: its 1.4.3 release notes state that macOS `process.memoryUsage().rss` reports physical footprint and its `maxRSS` reports peak footprint. A property named “rss” is therefore insufficient evidence of identical semantics across platforms and versions. Prefer OS collectors for cross-language comparisons. [E7]

### 7.2 Short-lived fixtures

M00/M10/M20/M30 have no meaningful steady-state resident set: they immediately exit.

For these fixtures, collect an OS-supported lifecycle peak if available and validate its coverage. Polling alone cannot guarantee that the true peak was observed. A process may start and finish between polls; label the result **sampled maximum** or **unavailable**, not measured lifetime peak.

Linux lifetime accounting can retain the previous image's high-water value across `exec`; current kernel source updates lifetime max-RSS from the old memory image. A heavyweight wrapper can consequently obscure a very small target's footprint. Use a small dedicated native launch path, document process creation/exec behavior, and validate with native controls and diagnostic post-exec evidence. Do not subtract a wrapper's peak from a child's peak: maxima are not additive components. [E8]

For detailed live mapping inspection, use a separate held companion with an inherited event/pipe wait after a precisely defined point. Report its extra dependencies and its own artifact identity. Do not present its footprint as an exact measurement of the untouched empty program.

On Windows, retain the child handle long enough for supported exit/peak queries, check every API return and disclose unavailable information. A zero from a failed memory API must not become 1 KiB or another fabricated positive value. Historical receipt compatibility can retain a numeric field only with an authoritative validity/status field that consumers must honor.

**Recorded Linux lifecycle observer control (2026-12-05; historical).**
The exact M00/M10/M20/M30 binaries from the retained P1 comparison in
[PR #14397](https://github.com/ormastes/simple/pull/14397) were staged on
tmpfs and measured separately from timing using the existing
`scripts/check/lib/startup_process_measure.py::gnu_time_rss` at
`8753ababb98b739a906263826321467ecdaef42b`. GNU time `%M` is in KiB;
each observation independently checked exit and exact stdout/stderr,
with a five-observation median per language and fixture.

| Fixture | Simple (KiB) | C (KiB) | Rust (KiB) |
|---|---:|---:|---:|
| M00 | 1304 | 1304 | 1336 |
| M10 | 1300 | 1304 | 1336 |
| M20 | 1300 | 1304 | 1336 |
| M30 | 1300 | 1304 | 1336 |

The independently run C empty native control reported 1304 KiB on all
three calls; a 32 MiB deliberately page-touched control reported 33304
KiB on all three. However, a static, exit-only tiny native image reported
no admitted value (classified unavailable by the GNU time collector). A fork+wait4 experiment
with the *same* tiny executable, differing only in the parent's touched
memory (0 or 32 MiB), yielded 0 or 32780 KiB. This is direct evidence
that launch history can contaminate a child lifecycle high-water.
These results are observer-reported lifecycle maxima, **not**
application-only or post-exec peak memory, private resident bytes, or a
basis for subtracting launcher memory or asserting equivalent running
size. No verified held-fixture smaps result exists. Native/current
release memory admission remains open; retain the raw observations in
`C:/dev/wt-perf/linux-marker-hosted-1205/{rss.log,rss-floor.log,rss.py,rss-floor.py}`.

### 7.3 Persistent algorithms and UI

Measure memory at named states:

| Point | Meaning |
|---|---|
| `R0-entry` | Entry reached before input preparation; diagnostic companion if necessary |
| `R1-prepared` | Input data loaded/generated, capacity allocated |
| `R2-first-result` | First useful operation complete |
| `R3-sustained` | Repeated work at a specified time/iteration range |
| `R4-idle` | Work complete plus a declared idle interval |
| `Rpeak-lifetime` | Peak over the whole measured lifecycle, when supported |

Report input storage, application heap, runtime metadata, generated code, compiler scratch retained by JIT, stacks/TLS, file-backed pages and shared services where attributable. Keep **allocated bytes**, **live bytes**, **committed capacity** and **resident pages** separate.

Use default GC/allocator policy for the main comparison. A forced-GC or explicit-purge result is a diagnostic row, with both latency and memory cost disclosed. Bun's own documentation separates JavaScript heap statistics from native allocations, illustrating why a language heap number alone cannot establish process memory. [E9]

Collect allocation count/bytes in diagnostic builds. “NoGC” is not a proof of no allocation, and a reserved arena is not necessarily fully resident. Conversely, a small file with a large BSS, touched heap or framebuffer can require substantial physical RAM.

### 7.4 Multiple applications and shared providers

For 1/4/16 concurrent instances and distinct applications, publish:

- Per-process current and peak metrics.
- System/process-group attributable resident memory where measurable.
- Shared code and asset pages, private writable pages and shared-service costs.
- Runtime cache state and which provider generation is used.
- Steady work and first-use latency under concurrency.

Do not sum RSS and call the total unique physical memory. The sum of per-process lifetime peaks is also not the group peak, because peaks can occur at different times. Use simultaneous observations or a supported group-peak collector, identifying whether shared pages, file cache and service charges are included. PSS is useful on Linux, but its proportions depend on other mappings/processes; freeze or disclose the comparison population. Static executables can share their own clean file-backed pages across instances. Dylibs can share clean code across different applications, while relocation dirtiness and mutable state remain relevant.

## 8. Common algorithm benchmark suite

### 8.1 Suite structure

The suite has three complementary levels:

1. **Matched kernel:** same algorithm, input and equivalent representation; isolates generated execution more closely.
2. **Idiomatic library/application:** each ecosystem's ordinary library/API; measures the outcome users receive.
3. **Stress/scaling:** varied sizes, distributions, memory pressure and concurrency; finds algorithmic and resource regressions.

Never mix these levels in one unlabeled ranking. A built-in native routine versus a handwritten language loop is a useful library comparison, but not an isolated JIT/codegen comparison.

Each workload has a fixture version, input generator/version, fixed seeds, dimensions, semantic contract, expected outputs, memory policy and timed boundary. Existing LCG, array, recursion, dictionary and string fixtures should be extended and versioned rather than replaced without continuity. [R4] [R5]

### 8.2 Initial common suite

| ID | Workload | Initial input family | Main signal and correctness oracle |
|---|---|---|---|
| **A01** | Fixed-width integer recurrence | Runtime seed and iteration count; 10k/1m/10m iterations as budget allows | Arithmetic, loop and call overhead; exact final u32 value |
| **A02** | Array reduction and filter/count | Contiguous u32/i32 arrays; predictable and mixed predicates | Bounds checks, vectorization, memory bandwidth; exact sum/count under declared overflow rules |
| **A03** | Sieve of Eratosthenes | Bounds 10k/1m/10m; byte-array and bitset variants separate | Loop/index/store quality and locality; prime count and bitmap digest |
| **A04** | Integer sorting | 1k/100k/1m items; random, sorted, reversed, duplicate-heavy | Comparison/movement/locality; sortedness plus permutation/result verification |
| **A05** | Binary and linear search | Fixed sorted keys and pregenerated hit/miss queries | Branching and cache behavior; exact aggregate of found indices |
| **A06** | Map build, lookup and update | Integer and string keys; hit/miss mixes and controlled key distributions | Hashing, allocation, collision behavior; independently verified final map and query sums |
| **A07** | String building and consumption | Many small fragments; ASCII and mixed Unicode | Capacity growth, copying and rope/materialization behavior; exact final bytes/digest |
| **A08** | UTF-8 traversal/search | ASCII, Korean, supplementary characters and combining sequences | Sequential decoding/search; scalar count, match positions and validated output |
| **A09** | Byte hashing/checksum | Same pinned CRC/hash algorithm; 4 KiB through large supported buffers | Byte-loop/codegen versus accelerated-library behavior; exact known digest |
| **A10** | Structured-text parsing | Same JSON bytes and fixed schema; small and multi-record inputs | Parser/text/allocation cost; exact extracted fields and errors |
| **A11** | Graph breadth-first traversal | Deterministic CSR graph; fixed vertices/edges, cycles and unreachable nodes | Irregular memory access and worklists; distance/reachability digest |
| **A12** | Allocate, traverse and release | Fixed-size nodes/records; declared live-set sizes | Allocator/runtime overhead and retained memory; object count and value digest |
| **A13** | FP64 dot product | Runtime arrays at several byte sizes | Numeric loop quality; predefined numeric tolerance and FP policy |
| **A14** | Blocked FP64 matrix multiply | 32/128/512 dimensions, reduced on constrained targets | Nested loops, locality and SIMD; same tiling in matched lane and numeric oracle |
| **A15** | Recursive function/call probe | Existing Fibonacci/call fixtures with runtime parameters | Call/return, recursion and tiering diagnostic; exact result |
| **A16** | Parallel reduction/worker scheduling | Fixed total work and 1/2/4/... workers where supported | Scaling, coordination and scheduling; deterministic combined result |

Start per-commit execution with M00–M30 plus A01/A02/A04/A07/A08/A11 and selected existing fixtures. Run the full suite in scheduled qualification. A15 is a microbenchmark, not the headline definition of general language speed. A16 is optional until correctness and worker semantics are established.

For A04 matched kernels, choose and pin an algorithm such as iterative heapsort or an agreed mergesort. Standard-library sorting is a distinct row. For A06, a matched open-addressing implementation fixes hash, capacity, probing and load factor; idiomatic `Map`/`Dict` rows may use different internals.

For A09, keep the algorithm and seed identical. A hardware-accelerated CRC or a different hash is not the same generated-code test. Pure-Simple, foreign and accelerated providers get distinct provider identities.

For A10, compare JSON with JSON under the same accepted-input and error semantics. A faster SDN parser processing a different format is a separate product experiment.

### 8.3 Data sizes and workload preparation

Publish element counts **and byte sizes**. Suggested buffer ladder for hosted numeric/byte kernels: 16 KiB, 256 KiB, 8 MiB and 128 MiB, adjusted to memory limits. These are reproducible sizes, not universal claims about L1/L2/LLC residency. Record the actual CPU cache hierarchy and whether data exceeds it.

Bare-metal/32-bit lanes select bounded smaller sizes and report the exact input. Do not compare a reduced Simple workload against a full-size reference or call an out-of-memory skip a speed result.

Generate inputs from a specified PRNG and seed outside kernel timing; include input generation/allocation in a separate end-to-end row. Restore mutable inputs between iterations. Repeated sorting must not accidentally time already-sorted buffers. Do not accidentally benchmark warm traversal of one tiny data set while claiming memory-bandwidth performance.

For every algorithm publish:

- **Kernel time:** prepared data to completed result; excludes preparation and report formatting.
- **Task time:** fresh process or declared service request through preparation, work and completed output.
- **Memory:** input size, peak lifecycle metric, live-state snapshot and scratch requirement.
- **Artifact size:** executable and required closure for that workload.
- **Build cost:** separately measured when optimization changes compile/link work.

### 8.4 Numeric and text equivalence

JavaScript Number's safe-integer range and `Math.imul`'s modulo-32-bit contract require deliberate workload matching. A u32 wrapping kernel must use equivalent wrapping operations and coercions; exact i64/u64 versus BigInt is a representation-cost comparison, not identical hardware-integer execution. [E10]

Fix these semantics in the fixture manifest:

| Domain | Required contract |
|---|---|
| Integer arithmetic | Width, signedness, overflow behavior, division/remainder and shift behavior |
| Floating point | f32/f64, reduction order, NaN/infinity cases, tolerance, FMA/reassociation/fast-math policy |
| Arrays | Element representation, bounds semantics, alignment policy and mutability |
| Strings | Byte sequence versus Unicode scalar versus grapheme semantics; encoding and normalization |
| Maps | Equality, ordering if observable, key representation and duplicate policy |
| Parsers | Syntax/version, accepted values, validation and failure semantics |
| Concurrency | Worker count, total work, ordering, completion and synchronization guarantees |

Use typed numeric arrays in the Bun matched-layout lane where appropriate. Never allow undefined signed overflow in a C reference while requiring defined overflow behavior in Simple. Strict FP and relaxed/vectorized FP are separate rows when their allowed transformations differ.

A UTF-16 code-unit loop is not equivalent to UTF-8 scalar decoding. Korean text is useful in the corpus, but also include supplementary and combining characters to exercise distinctions that BMP-only examples miss.

### 8.5 Prevent deleted or deferred work

Use runtime-supplied inputs and externally checked results. Inspect selected optimized code or diagnostic counters when suspiciously large speedups suggest work was removed.

A checksum or black-box helper does not by itself prevent constant folding of compile-time inputs; Google Benchmark explicitly documents this limitation. Avoid putting a volatile access, foreign call or full optimization barrier in every inner-loop iteration, because that changes the computation being studied. [E11]

String-building benchmarks must consume and verify the full contents. Measuring only string length can omit the eventual output/search work. Rope streaming is valid when it satisfies the task; require contiguous materialization only in a separately named flatten-to-buffer workload. Publish build-only diagnostics separately and include useful byte consumption in the end-to-end result.

Verify full semantics before admitting timing: a scalar checksum can collide. Use independent expected data or multiple invariants as appropriate, including sortedness/permutation, graph distances, parser fields and exact output bytes. Keep oracle computation outside the measured kernel unless validation is the workload.

### 8.6 Complexity and performance-defect detection

Run geometrically increasing problem sizes and fit/inspect growth with memory and cache boundaries in view. Flag likely quadratic copying, nested lookups, repeated UTF traversal, dictionary rebuilds and layout sorting. Scaling ratios are evidence for investigation; cache effects and fixed overhead mean they do not prove asymptotic complexity by themselves.

Use existing lint/LSP diagnostics for potentially expensive source patterns and runtime profiles for confirmation. A loop-to-map/filter/reduce rewrite is accepted only if it preserves semantics and improves measured work or readability without hidden intermediate allocations. Collection pipelines are not automatically faster than loops.

### 8.7 Recorded A01 native kernel and task diagnostics (2026-12-05)

These are **recorded diagnostics, not current release qualification**. They use
the exact matched A01 `lcg_u32` fixture and production kernel from source
`e1e87a08d6d54db3d21ea3368e35f13fc2fbe039`: fixture SHA-256
`c2b7554fd7bb475e622377f68325a9cb7660727074d06829e0f68158d03d50e6`,
kernel source SHA-256
`9a989a2b66f3688e4624334dbff9892078fe207710f04cf319d163c704539258`.
Each lane receives runtime seed 123 and 10,000 / 1,000,000 / 10,000,000
iterations, with the same modulo-2^32 recurrence. Independent arithmetic
oracles and exact output/status checks accepted every measured observation.

**Historical Windows x86-64/MSVC.** The published [RC71 Phase 4 full CLI](https://github.com/ormastes/simple/releases/tag/rc-1.0.0-rc.71)
has source `8d226d6a95bdcd854be5c912e1ffa54781485a84`, exact binary
SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`,
and published runtime-source package SHA-256
`805385cfe6000850f00d4a0c9e9d787d59317b0a7c56ec3283882e23146da545`.
The source-interpreter attempt failed before the kernel (argv was nil;
unresolved receiver `len`); no interpreter/JIT result is admitted.
The native diagnostic used the historical runtime package, default optimization
profile (one-binary packaging does not select release optimization), and LLVM.
The first build timed out after 26 runtime units; all 26 object digests and
470 distinct dependency files were verified. A same-source continuation
without explicit cold SCV initialization hit both application module caches
and 26 direct runtime-header cache entries, linked successfully, and produced
the byte-exact greeting/checksum for the supplied arguments.
Executable SHA-256
`0eec0080a32d6e82e8cf132ccdfef2d6faca072e8b890d878cef9f32005d8e4f`.

The direct task controller ran 30 randomized fresh-process blocks (360
observations), with a monotonic clock around direct process creation through
completion, excluding build, hashing and report work. No kernel-only
inference follows from these noisy Windows launch times. C uses the existing
default text API and emits CRLF; Simple, Rust and Bun emit LF. Bytes were
retained and verified without normalization. The C row is therefore a
default-text-API semantic comparison, not a strict byte-equivalent row.

| Runtime/fixture mode | Artifact file bytes | 10k task p50 / p95 (ms) | 1m task p50 / p95 (ms) | 10m task p50 / p95 (ms) |
|---|---:|---:|---:|---:|
| Simple RC71 native default | 498,176 | 53.522 / 1,336.715 | 76.302 / 2,458.968 | 95.577 / 3,811.050 |
| C clang 23.1.2 MSVC O2, CRLF | 145,920 | 68.231 / 1,362.659 | 63.721 / 1,549.268 | 62.022 / 3,627.998 |
| Rust 1.101.0-nightly MSVC -O | 139,776 | 82.207 / 3,738.369 | 98.867 / 2,521.423 | 78.391 / 2,546.058 |
| Bun 1.4.5 source, installed executable only | 115,378,776 | 100.646 / 1,418.944 | 131.212 / 1,452.135 | 168.659 / 1,425.217 |

p95 is descriptive (30 samples, not a production-tail estimate); launch
variance is large. Paired block-resampling 95% intervals for Simple/C
task median ratios are [0.612,1.028], [0.762,1.964], [1.327,2.438].
The Simple PE includes 357,766 text bytes, 66,792 rdata bytes and 62,337
TLS section bytes; these are image payloads, **not** resident memory.
Full deployment closure and runtime memory were not measured. Go was
unavailable in this run. Bun's row includes its installed executable size
only; it is not an AOT or complete deployment-size claim.

**Kernel-only diagnostic.** The exact Simple COFF module object (646 bytes,
SHA-256 `31978ebafa8cb01ea6ed7f343341cf05c4c3765e9d9b924913945fde56421da8`)
was linked into a separate C timing driver with independently compiled,
matching C and Rust recurrence functions. Its verified x64 calling convention
takes the seed in ECX, count in RDX and returns EAX. No language runtime or
argument adapter is replaced in the measured application: this is a different,
explicit kernel-only component executable, timed around only the three
calls with QPC and randomized call order. Thirty independent processes per
input passed the arithmetic oracle.

| Windows kernel | 10k median (us) | 1m median (us) | 10m median (us) |
|---|---:|---:|---:|
| Simple historical emitted COFF | 34.800 | 3,488.550 | 34,897.750 |
| C O2 | 2.000 | 192.800 | 1,939.800 |
| Rust -O | 2.000 | 192.850 | 1,937.550 |
| Simple / C | 17.400 | 18.094 | 17.990 |

The old Simple loop keeps state and count in stack slots on each iteration;
C/Rust combine eight recurrence steps in registers. A separately requested
historical `--profile=prod --opt-level=standard --emit-object` build rebuilt
both modules and retained a kernel object **byte-identical** to the default
kernel. Its aggregate COFF relocatable link failed (the required GNU BFD
`ld -r` tool was unavailable); no optimized application executable or
qualified release-mode task-time result is claimed. The older producer
rejects the newer spelling `--profile=release` before code generation.

**Linux x86-64 optimized P1 diagnostic.** The actual successful rung-1
handoff from [run 47112955590](https://github.com/ormastes/simple/actions/runs/47112955590)
(source `0420ce10fabb92ca4660f73a8b7b8132feb39ee1`, compiler SHA-256
`765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`)
compiled the same fixture with historical prod/standard policy to ELF
objects in an isolated WSL diagnostic lane. This is a seed-native **P1
producer handoff, not admitted Stage 3/4 tooling**. The actual Simple kernel
object (824 bytes, SHA-256
`1b6f099180ea1922feabc7f1b1d9cfed1eb752647e0a67db5ccc4ffcd4aeb5d2`)
has the register-only eight-step recurrence, not the historical Windows
stack loop. It was linked with matching clang 18.1.3 O2 C kernel in a
separate diagnostic driver. Monotonic RAW call timing, randomized order,
30 independent processes per input, all oracle checks passed.

| Linux WSL kernel | 10k median (us) | 1m median (us) | 10m median (us) |
|---|---:|---:|---:|
| Simple P1 optimized ELF | 1.900 | 192.800 | 1,947.600 |
| C O2 | 1.950 | 192.800 | 1,954.600 |
| Simple / C | 0.974 | 1.000 | 0.996 |

Paired block-resampling intervals are [0.905,1.056], [0.872,1.001],
[0.903,1.020]; these do not establish universal superiority. The near-parity
kernel is evidence that the recurrence's language semantics do not require
the historical stack-loop overhead. Host/OS/tool/producer differences forbid
attributing the Windows–Linux contrast to a single platform or pass.
The private diagnostic tool launcher was not invoked by the compiler's
absolute tool resolution, so exact optimizer argv remain **unobserved**;
the emitted object and actual executed kernel are evidence, not a tool-argv
receipt.

Current inspected source `d9c2d48b1fb599f926b51327c9eeb27ab5c4e8aa` resolves
Dev to Cranelift/standard, Debug to LLVM/none and Release to
LLVM/aggressive/ThinLTO. The non-strict direct LLVM object path prefers
clang and enables hosted IR passes for speed/standard/aggressive; bootstrap
and debug suppress those passes, and strict non-LTO llc admission retains
its existing policy. A current release executable and its actual tool
command must establish which path ran. Do not weaken strict tool authority,
target placement or safe bounds semantics on this evidence. Add the
effective optimization/tool/profile/IR-pipeline receipt to future A01
admission; require a current Windows and Linux release-mode run before
claiming closure or speed qualification.

**Raw receipts (retained local evidence, not repository payload):**
under `C:/dev/wt-perf/remaining-algorithm-registry-evidence-20261202/`,
`rc71-published-p4-diagnostic/lcg-matched-task-raw.json` SHA-256
`077d7a971e22dcad53887bfb6ddad59d6bcb2826151332ee478f3d9eee9fffdc`;
`rc71-published-p4-diagnostic/reference-lcg/kernel-raw.json` SHA-256
`399a38cc794d574341991861ee31d1f89ae9952f19a28e89025947f5d7bcd53b`;
`linux-p1-lcg-opt-control/kernel-raw.json` SHA-256
`a14c8e28d5acdc7463b585d03c7d4877224063f364071aa74892a1c79de0249f`.
The adjacent provenance, source, build/continuation and optimizer-result
receipts, exact object digests, benchmark controllers and disassembly
preserve the reproduction path. None of these rows is a newly admitted
current release benchmark.
### 8.8 Recorded A02/A04 native kernel diagnostics (2026-12-05)

These are **historical diagnostic controls, not release qualification**. Both
use the retained Linux x86-64 pure-Simple P1 LLVM producer (source
`0420ce10`, SHA-256
`765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`)
with `--profile=prod --opt-level=standard --emit-object`. The emitted
objects were linked with the actual three runtime translation units
(`runtime_native.c`, `runtime_legacy_core.c`, `runtime_core_intrinsics.c`)
from the producer lineage, runtime archive SHA-256
`05761d00b4b8c9ba0d0d4c6865d73c5eb21baafb20aee9b0206dd9b885a010e2`.
C and Rust controls use O3, runtime C O2. Neither input preparation nor
post-kernel correctness checks are timed.

**A02 matched reduction/filter/count:** source `d9c2d48b`, seed
123456789, 567 checked calls (three processes × 21 interleaved trials
per language per size), pinned guest CPU 40. Median kernel times:

| Elements | Simple | C | Rust |
|---:|---:|---:|---:|
| 4,096 | 0.0480 ms | 0.0028 ms | 0.0024 ms |
| 65,536 | 1.0443 ms | 0.0392 ms | 0.0392 ms |
| 2,097,152 | 27.4967 ms | 1.5371 ms | 1.4609 ms |

Simple uses word-backed runtime arrays and allocates a return tuple; C and
Rust use dense u32 arrays and stack results. Object SHA-256
`9cd262caba11e28b7ce337bff39d0368335d6a47d63910225f2c6157ae8778b3`.
The largest case is 17.9× C. Disassembly retains two array-length calls in
the loop, a conditional bounds-check slow call, and the typed u32 getter.
Hoisting requires proven receiver stability, alias/effect and nontrapping
conditions plus dominance; the existing collection pass does not grant it
for arbitrary caller-owned arrays. Do not blanket-disable bounds checks.
An optional optimized lane would need a pre-MIR sealed runtime-artifact/ABI
proof, a closed link-input plan, and final defining-symbol identity validation.
A warm link-input hash alone is not that proof; do not publish on mismatch
or eagerly compile the C runtime merely to enable optimization.

**A04 matched iterative heapsort:** source
`79055e64f4465cddca3f3e779c7e213e1db116b6`, exact kernel SHA-256
`6de443c434343a2f78f85803a898b828bebc59ffb56878dd110bc8fb98cab2a6`,
object SHA-256
`fc2fd48564dbd6b3d6045a592d72c3a5f0d7167202dbe9fc18d748c5840b5e4e`.
Copy and heapsort (including output allocation) are timed. One whole-process
shape run contains one warmup and nine rotated samples per language.
All 135 measurements passed exact element-by-element independent qsort
validation; the original input remained unchanged. Median times:

| Input | Simple | C | Rust |
|---|---:|---:|---:|
| 1,000 random | 0.594 ms | 0.069 ms | 0.065 ms |
| 100,000 random | 98.466 ms | 11.608 ms | 11.275 ms |
| 100,000 sorted | 98.042 ms | 6.298 ms | 6.308 ms |
| 100,000 reversed | 75.094 ms | 5.386 ms | 5.377 ms |
| 100,000 duplicates | 90.150 ms | 7.186 ms | 7.165 ms |

This A04 WSL run was not affinity-isolated, so contention may affect
timings. No bounded lifetime memory metric was collected, and Simple result
arrays remain allocated until the short diagnostic process exits. A04
compares tagged-word storage to dense i32. The emitted generic
`rt_array_get/set/len/push` and explicit bounds checks are candidates,
not independently measured causal costs.

**Representation and type-proof gap.** In
`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, the typed runtime
getter selection covers U8/U32/U64/F64, but not I32. The u32 typed word
helpers normalize tagged words and packed 64-bit elements rather than
providing dense four-byte storage. Hosted C has `rt_typed_words_i64_at`
with signed unboxing, but the pure-Simple runtime lacks the matching
surface, and packed layouts have distinct semantics. The public
`perf_sugar.alloc_i32` helper delegates to an interpreter-only allocation
extern, not an admitted native dense i32 buffer. Existing FixedArray wraps
a generic array. Do not switch signed comparisons to u32, introduce a
C-only ABI, or identify an unsigned fixture as equivalent. A dense signed
storage lane requires an actual representation contract, checked reads
and writes, signed-extrema/negative-index/alias controls, and target
runtime parity. Preserve the generic lane.

Raw local diagnostic evidence and scripts (not installed release artifacts):
`C:/dev/wt-perf/remaining-algorithm-registry-evidence-20261202/linux-p1-array-a02-control/`
and `C:/dev/wt-perf/a04-latest-p1-20261205/`. Full target qualification,
allocation attribution, and clean release rerun remain pending.

### 8.9 Recorded A08 UTF-8 task and packed-byte diagnostic (2026-12-05)

**Historical diagnostic only.** The identical retained Linux x86-64
pure-Simple P1 producer and genuine three-unit runtime composition from
§8.8 compiled the exact A08 source from
`266f622635653a174ad76b78bc5d0d48aa345119` in 3.57 s.
Kernel source SHA-256
`413c124c197e4b4f02de5e54009407d36b492884128d3cf42e84b0e096ba9674`;
object SHA-256
`3023f2202d7f430af8aca5f3345a9358f23e92451a4e78a7795ae528331c6c3a`.
The C/Rust controls use the existing same-algorithm fixtures with input
and formatting-output wrappers (C/Rust O3, native C runtime O2).

The timed task includes allocation, corpus construction, explicit
UTF-8 decoding/search, hash, and result formatting; excludes stdout
and process startup. There is no independent prepared-input scan export.
All 81 timed calls (nine rotated per language per size; one process per
size; CPU41 affinity; one warmup) checked complete summary text against
an independent Python Unicode-scalar oracle. Fragment counts 0–7 also
passed one untimed observation per language. The fixed corpus contains
only valid UTF-8; this is not malformed-byte decoder qualification.
Median task and Simple corpus-only times:

| Fragments | Simple task | C task | Rust task | Simple corpus only |
|---:|---:|---:|---:|---:|
| 10,000 | 1.2105 ms | 0.1101 ms | 0.1268 ms | 1.1054 ms |
| 100,000 | 11.6592 ms | 0.9853 ms | 1.1451 ms | 10.3093 ms |
| 1,000,000 | 135.4406 ms | 10.1993 ms | 12.3321 ms | 124.7212 ms |

The exported corpus-only function was independently timed for 27
observations, checking every returned byte and length. Corpus construction
is the dominant demonstrated opportunity; the independent runs cannot
be subtracted to estimate exact decoding costs. The corpus object calls
generic `rt_array_repeat`, `rt_array_set`, array lengths and bounds
checks; offset reads use `rt_array_get` and `rt_value_as_int_wide`.
The task uses the checked byte getter. The generic repeated [u8] array
uses word slots, not dense octets.

**Separate explicit packed-allocation diagnostic.** An external copy of
the exact fixture changed only its corpus allocation to the existing
`rt_byte_array_new_len` runtime extern (not a change to the repository
fixture or production compiler). The packed object SHA-256 is
`11e7a123d5e921b843408c528c7792b4592aaafa3809ccb20632da4294f93eec`.
The same full-text oracle passed all 81 task observations and 0–7 controls;
27 separate corpus observations additionally validated the actual
`rt_array_is_byte_packed` flag, length and every byte.

| Fragments | Packed task (Simple) | Packed corpus (Simple) |
|---:|---:|---:|
| 10,000 | 1.0181 ms | 0.8858 ms |
| 100,000 | 10.9497 ms | 8.8951 ms |
| 1,000,000 | 112.8760 ms | 94.0231 ms |

These independent runs suggest a storage benefit; they are not a
controlled causal ratio or full-runtime memory measurement. The scope
is successful allocation of valid nonnegative counts. Both generic and
packed temporary arrays can remain allocated until their short process
exits. No product speed or memory claim is admitted.

**Current owner and safety gap.** `lower_array_repeat` in
`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl` uses
the generic runtime ABI and records runtime-array identity, not packed
representation or nonescape. In hosted C, repeat clamps negative count
to zero, while the explicit packed allocator uses an unsigned count.
The pure-Simple packed allocator also has its own length contract.
The generic setter supports both layouts; the existing specialized
`rt_bytes_u8_set` is a runtime surface, not demonstrated production
lowering. The corpus returns across a function boundary, so a
fresh-local-only proof cannot establish its representation invisibility.
Before any transparent selection, require exact type/value/count proof,
negative and zero-length parity, bounds, byte/extrema and allocation
failure controls, alias/escape and representation-sensitive FFI checks,
and both runtime-family/target parity. Keep the generic fixture and
separate explicit storage lane; no benchmark-name/literal recognition.

Evidence path: `C:/dev/wt-perf/a08-latest-p1-20261205/` (exact sources,
objects, oracle, controllers, raw samples, packed variant and corpus
checks). Formal release qualification and current compiler activation
remain unmeasured.

### 8.10 Recorded A11 CSR breadth-first search and capacity companion (2026-12-05)

**Historical native component diagnostics, not current release
qualification.** The retained Linux x86-64 pure-Simple P1 and genuine
three-unit runtime composition from §8.8 compiled the exact A11 kernel
from `b374ee3bd0394f970c7e441e9b161b1db013b4d9` in 4.25 s. Kernel
source SHA-256
`7652ad03e17c485fa648ef5da6267fe8a51449401594e32c393f85cf15f67846`;
object SHA-256
`0e6832951fc137c432ad8a059ef15d4ca1e1856cd36163ca6bbbab166a92a110`.

The prepared graph contains two disconnected components, a ring edge
in each row and seeded random edges for degree greater than one. The timed boundary includes distance
and queue allocation/initialization and BFS; it excludes graph
construction, full distance validation and output formatting. The exact
C/Rust traversal bodies are unchanged (O3; genuine C runtime O2).
Simple uses growing generic word arrays; C and Rust reserve dense
i32 scratch capacity n. All 108 timed observations (nine rotated per
language/shape, one warmup, separate process per shape, guest CPU41)
passed independent Python deque shortest-distance-vector checks;
both input CSR arrays remained unchanged on Simple calls. Untimed
one/eight-vertex and invalid-source controls passed.

| Vertices / Degree | Simple | C | Rust |
|---|---:|---:|---:|
| 1,000 / 8 | 0.2511 ms | 0.0168 ms | 0.0170 ms |
| 100,000 / 1 | 11.0795 ms | 0.4986 ms | 0.5602 ms |
| 100,000 / 8 | 36.5939 ms | 4.1119 ms | 4.5482 ms |
| 100,000 / 16 | 57.6161 ms | 6.6883 ms | 8.4496 ms |

The sparse degree-one case exposes substantial per-vertex work even
without many edges. The generic kernel disassembly has static call
sites for eleven array lengths, eight bounds checks, six gets, three
pushes, two sets, and five wide-integer boxing calls. These counts are
not dynamic profiles or measured individual causal costs.

**Capacity-aware allocation companion:** the independent variant keeps
the same valid CSR algorithm and ordering, initializes n distances
to -1 and n queue slots to zero in bulk, then uses head/tail indices.
Marking a vertex before it is enqueued bounds the queue at n.
All array accesses remain checked. C/Rust still reserve n and
the Simple queue is initialized (not uninitialized capacity).
An interleaved same-process four-lane comparison used the one object
containing both Simple versions, SHA-256
`10f359eb8ba8854a1b8e7cd2efeb164519503eb44e0b5533471b48b3d757db4f`,
nine rotated trials per language/shape (144 timed observations),
CPU41, exact full distance vectors per call and invalid-source
controls. Median kernel times:

| Vertices / Degree | Simple generic | Simple capacity | C | Rust |
|---|---:|---:|---:|---:|
| 1,000 / 8 | 0.2549 ms | 0.2052 ms | 0.0167 ms | 0.0189 ms |
| 100,000 / 1 | 11.6778 ms | 7.9951 ms | 0.5691 ms | 0.6341 ms |
| 100,000 / 8 | 43.6879 ms | 39.0310 ms | 4.8644 ms | 5.2064 ms |
| 100,000 / 16 | 73.2257 ms | 71.1489 ms | 8.3990 ms | 9.9467 ms |

This changes allocation *and* queue cursor strategy together; it does
not isolate the cost of either alone. Per-degree median improvements
are approximately 19.5%, 31.5%, 10.7%, and 2.8%. Generic storage and
runtime calls remain a candidate bottleneck; no dense i32 claim or
memory comparison follows. Simple output arrays were released after
validation; scratch allocation lifetime was not measured.

[PR #14412](https://github.com/ormastes/simple/pull/14412) adds the separate opt-in
`csr_bfs_capacity_1k` and
`csr_bfs_capacity_100k` companion cases, which use the exact existing C/Rust/
Go/JS/Python peer files and graph oracle, preserving the original
Simple benchmark IDs and source. The exact new implementation,
including its unchanged common graph generator, emitted the same
object SHA-256 as the measured capacity ablation. Native real-runtime
controls checked six custom vector/source cases, ten CLI exact-byte/
status cases and full distance vectors in both Simple/C/Rust paths
for seven graph shapes. The modern PERF-A11 SSpec is present; the
historical producer lacks the `test` command, so SSpec execution and
current release qualification remain open. Registry/oracle selftests
passed with 52 opt-in IDs. No benchmark-specific compiler recognition.

Raw evidence: `C:/dev/wt-perf/a11-latest-p1-20261205/` (including
`capacity/` and `implementation/`, source/object hashes, independent
oracles, raw observations and retained native controls).

### 8.11 Recorded A07 matched byte-building task (2026-12-05)

**Historical component diagnostic only.** The same retained Linux P1
and genuine runtime composition as §8.8 compiled the exact A07 source
from `266f622635653a174ad76b78bc5d0d48aa345119`, source SHA-256
`413c124c197e4b4f02de5e54009407d36b492884128d3cf42e84b0e096ba9674`,
native kernel object SHA-256
`bd9ba2e486abf264d447eca48920cf76c1c58faa2f543583a22bf74a5f662967`.
The corpus is the same valid UTF-8 fragment stream as A08, but A07
consumes every byte using a byte checksum (not scalar decoding and
not an idiomatic string-builder comparison).

The task includes corpus creation/allocation, full byte checksum and
result formatting; the independently measured constructor returns the
corpus, with all bytes and length checked and release outside timing.
C/Rust O3 dense-byte controls and Simple generic word-backed arrays
use the same algorithm and exact returned text. CPU42 WSL affinity,
three processes × nine samples per phase/language/size. All 588 calls,
including 486 timed observations and 0–7 fragment controls, passed
the independent oracle. No startup or stdout I/O is included.
Median times:

| Fragments | Simple constructor | C constructor | Rust constructor |
|---:|---:|---:|---:|
| 10,000 | 0.8803 ms | 0.0451 ms | 0.0620 ms |
| 100,000 | 8.6371 ms | 0.4874 ms | 0.6920 ms |
| 1,000,000 | 88.4832 ms | 4.8094 ms | 6.6447 ms |

| Fragments | Simple task | C task | Rust task |
|---:|---:|---:|---:|
| 10,000 | 1.2261 ms | 0.1394 ms | 0.1532 ms |
| 100,000 | 11.2528 ms | 1.3890 ms | 1.4667 ms |
| 1,000,000 | 137.0143 ms | 16.7530 ms | 18.7230 ms |

At the largest size the observed Simple/C ratios are 18.398 for
constructor and 8.178 for complete task. This confirms that corpus
construction is a distinct measured opportunity shared with A08,
rather than attributing all time to formatting or UTF-8 traversal.
Separate phases are not a causal subtraction. Emitted construction
uses repeat, per-fragment offset array lengths/gets/unboxing and
conditional bounds, then per-byte checked read and generic set.
The checksum loop retains length and typed byte getter operations.
No current source change is admitted: automatic packed storage and
safe invariant lowering require the proof described in §8.8–8.9.
A hosted typed-byte setter is not by itself a cross-runtime,
semantics-preserving replacement for generic stores.
Evidence: `C:/dev/wt-perf/a07-latest-p1-20261205/`
(raw.tsv, summary.txt, checks.json, oracle.tsv, provenance.json,
kernel.disasm.txt). Current release qualification remains open.

### 8.12 Recorded A13 strict FP64 and explicit packed-storage diagnostic (2026-12-05)

**Historical native component diagnostic.** The same retained Linux P1
and genuine three-unit runtime composition from §8.8 compiled the exact
A13 source from `5cba6c3fe605d18721c40abca7a8716d106c26eb` in
3.39 s. Source SHA-256
`80186980cc29680b2a8265da9c7f5b7a3c1b8f6c1abd9007a2ff08ffd8cf4d5e`;
object SHA-256
`aa8698659cba10fffd0c76922f193e960aa2667a5165c8c3a31424ea8e86ea87`.

The prepared inputs are binary-exact multiples of 1/8 and 1/16.
Every generated Simple input was validated bit-for-bit. The independent
integer-scaled oracle sums the signed integer products and divides
by 128, with all intermediate sums exactly representable; each returned
f64 or scaled i64 was checked exactly. Prepared kernel timing excludes
array creation; task timing includes array creation, generation,
dot and scaled result, excludes stdout/formatting and startup.
C and Rust O3 wrappers follow the same recurrence and reduction order;
C uses explicit no-contract/no-fast-math flags. Untimed n=0/1/2/7/31
controls and invalid length/empty input controls passed (the latter
Simple contract specifies zero). Nonassociative
`[1e16,1,-1e16] · [1,1,1]` and contraction-sensitive
`[-1,1+2^-27] · [1,1-2^-27]` returned +0 in all three languages.
These are specific strict-order controls, not global FP-mode
qualification.

All 162 timed calls passed; nine rotated samples per language per
size/phase, one warm-up, guest CPU43 affinity, separate processes per
size/phase. The A15 diagnostic also used CPU43 near this run; mutual
interference cannot be excluded. Median prepared kernel and task times:

| Elements | Simple kernel | C kernel | Rust kernel |
|---:|---:|---:|---:|
| 1,024 | 0.0341 ms | 0.0011 ms | 0.0011 ms |
| 16,384 | 0.5374 ms | 0.0160 ms | 0.0160 ms |
| 524,288 | 19.1302 ms | 0.7411 ms | 0.5767 ms |

| Elements | Simple task | C task | Rust task |
|---:|---:|---:|---:|
| 1,024 | 0.1412 ms | 0.0154 ms | 0.0060 ms |
| 16,384 | 2.7373 ms | 0.4392 ms | 0.1640 ms |
| 524,288 | 76.0235 ms | 8.8126 ms | 7.4569 ms |

Executed object disassembly shows scalar `mulsd/addsd` pairs, not
packed FP arithmetic or FMA, in all three kernels. C and Rust have
five static multiply/add pairs (including their unrolled loops);
Simple has one pair and ten static call instructions, including
array lengths, checked typed getters and bounds. The generic
`rt_array_repeat` allocation uses word slots; the hosted typed f64
setter boxes via `rt_value_float` when the packed flag is not present.
No dynamic allocation count or individual causal cost is measured.

**Explicit packed-f64 prepared input diagnostic:** the same exact
compiled dot kernel was called with genuine hosted-runtime
`rt_array_new_with_cap_f64` (F64_PACKED) arrays filled using
`rt_typed_f64_push` before timing. The generic lane is unchanged;
no compiler, fixture, or runtime source was modified. Both input
representations passed the full bitwise oracle. The existing packed
API additionally preserved +0/-0, infinities and quiet NaN payload
on retrieval; a NaN dot returned NaN (not a claim of arithmetic NaN
payload preservation). Strict-order controls passed. Independent
CPU44, 108 timed calls, nine rotated samples per lane/size, median
prepared kernel times:

| Elements | Simple generic | Simple explicit packed | C | Rust |
|---:|---:|---:|---:|---:|
| 1,024 | 0.0354 ms | 0.0227 ms | 0.0010 ms | 0.0010 ms |
| 16,384 | 0.5028 ms | 0.3190 ms | 0.0146 ms | 0.0146 ms |
| 524,288 | 19.5134 ms | 12.3598 ms | 0.8544 ms | 0.6942 ms |

The largest packed kernel is approximately 36.7% below generic
but still 14.5× C. This is a prepared representation comparison,
not a task benchmark: allocation was outside timing. It supports
the checked-access/runtime-call optimization hypothesis, not an
unsafe reassociation or blanket scalar-to-vector transformation.
No pure-Simple runtime-family packed ABI equivalence is established.
No current product qualification or measured memory claim follows.

Raw evidence: `C:/dev/wt-perf/a13-latest-p1-20261205/` (including
`packed/`, actual producer object, controllers, raw observations
and linked disassembly). A14 remains separate/unmeasured in this lane.

### 8.13 Recorded A15 scalar recursive-call diagnostic (2026-12-05)

**Historical native component, not a release claim.** The same retained
Linux P1 producer compiled the exact A15 source from
`fad4366d6466e96c95944727162c3e72cb2fe5c4` in 3.35 s, source SHA-256
`9ab2b67c00db2a0b7a38f6f44eca3d686f599ec154692d20f8a673db35f8e7bb`;
pure scalar kernel object SHA-256
`2ee66e229253aad669bd3b9a55921062a6f6c2afe4d5f0e93a5500c4575adefd`.
No runtime was needed by the selected scalar kernel. The same
recursive workload with runtime-supplied n was compared with C/Rust O3
and independently checked against an iterative oracle, including
the accepted range and invalid inputs -1 through 33. All 897 calls
passed, including 756 timed calls (three processes × 21 trials
per size/language), interleaved on WSL CPU43. Potential overlap with
the nearby A13 CPU43 diagnostic is disclosed above.

| n | Simple | C | Rust |
|---:|---:|---:|---:|
| 20 | 0.0247 ms | 0.0247 ms | 0.0247 ms |
| 25 | 0.2959 ms | 0.2824 ms | 0.2954 ms |
| 30 | 3.4413 ms | 3.4119 ms | 3.3927 ms |
| 32 | 9.0599 ms | 9.0152 ms | 8.9471 ms |

All three generated kernels legally transform one recursive branch
into a loop; this is not evidence of raw two-call recursion cost.
The n=32 Simple/C ratio is 1.005 in this run. The contrast with
array kernels supports investigating runtime-array operations without
concluding general C parity. No source change or current release
qualification is implied. Raw evidence:
`C:/dev/wt-perf/a15-latest-p1-20261205/` (summary, raw observations,
checks, provenance and disassembly).

### 8.14 Recorded A05 search and A09 Adler-32 diagnostics (2026-12-05)

**Historical diagnostic only, not current release qualification.** Both experiments used the same retained Linux x86-64 P1 producer 0420ce10fabb92ca4660f73a8b7b8132feb39ee1 (SHA-256 765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b), LLVM prod/standard object-only build, and the genuine three-unit C runtime composition from §8.8. The Simple array layout is runtime word-backed, while peers use dense i32/u8 storage; these are matched algorithm/semantic diagnostics, not identical physical layout, production or whole-process startup measurements. C and Rust reference controls use their corresponding loop algorithms, O3, with no accelerated checksum. Every row uses runtime inputs and an independent result oracle. Rust uses safe slice indexing after the validated diagnostic C ABI boundary.

**A05 search.** The exact source from fad4366d6466e96c95944727162c3e72cb2fe5c4 has SHA-256 bf4077bf9162f8a52ab9c7c73742466999696abb6f6e7c58a4d0e8d2c580772d; kernel object SHA-256 7706ca3bd332be837eb8e182547bf24dc9ae5c00c90e85d807689273126b4fc4. The initial disk preflight stopped before compilation; after resource recovery the actual object build exited 0 at the 3459-ms internal cache-save landmark. WSL CPU 44; three independent processes × nine interleaved measured calls per language, phase and size (27 per cell). Across the entire control there are 972 timed calls, 1116 validated task returns, 530,466 individually verified query indices and 20,019,216 verified prepared input elements. The sorted keys are 2*i; the query schedule alternates present and absent values with the pinned slot recurrence. Empty/single/small arrays and negative/out-of-range targets are checked. Prepared search times input generation outside the timer; complete task includes fresh input creation and the query/digest task. All tasks verify exact hit/count digest; each process also tests every individual index against the independent known-key oracle. Deallocation and verification are outside the timing boundary; the Simple task returns an allocated tuple while C/Rust write the stack result. No per-access bounds check was removed.

| Keys / queries | Search | Boundary | Simple p50 ms | C p50 ms | Rust p50 ms | Simple/C |
|---|---|---|---:|---:|---:|---:|
| 128 / 256 | Linear | Prepared | 0.3025 | 0.0138 | 0.0134 | 21.92 |
| 128 / 256 | Linear | Complete | 0.3536 | 0.0140 | 0.0136 | 25.26 |
| 1,024 / 4,096 | Linear | Prepared | 41.1301 | 1.2722 | 1.2974 | 32.33 |
| 1,024 / 4,096 | Linear | Complete | 44.1426 | 1.2412 | 1.3050 | 35.56 |
| 10,000 / 1,000 | Linear | Prepared | 95.7860 | 2.7812 | 2.7923 | 34.44 |
| 10,000 / 1,000 | Linear | Complete | 102.8997 | 2.8499 | 2.7593 | 36.11 |
| 1,024 / 4,096 | Binary | Prepared | 0.6795 | 0.2666 | 0.2498 | 2.55 |
| 1,024 / 4,096 | Binary | Complete | 0.7141 | 0.2878 | 0.2578 | 2.48 |
| 100,000 / 10,000 | Binary | Prepared | 3.1320 | 1.2481 | 1.1874 | 2.51 |
| 100,000 / 10,000 | Binary | Complete | 4.5319 | 1.3676 | 1.2451 | 3.31 |
| 1,000,000 / 10,000 | Binary | Prepared | 5.2273 | 2.2645 | 2.2768 | 2.31 |
| 1,000,000 / 10,000 | Binary | Complete | 16.7488 | 2.5109 | 2.2355 | 6.67 |

The emitted object retains rt_array_len, rt_array_get, a conditional slow bounds-check call and tagged-word handling in both search paths; input construction uses generic rt_array_repeat, rt_value_int_wide and rt_array_set. Linear search magnifies per-element runtime dispatch; binary search has far fewer visited entries. Fresh input cost remains visible rather than being implicitly excluded. This supports existing dense typed-storage and proven invariant-lowering work, not an unsafe global elimination of array bounds or generic runtime checks.

**A09 Adler-32.** The retained A09 source SHA-256 761e90d842aaab6fd38d9555d02ddb427a32218225fea4cfc3081e57e8ea1715 and bench SHA-256 ba3e2a9d7175bb2d8a54d8dab867ebb6e868de455c3126dc9cd7b48fb649dd90 were independently matched to release source 4eddfc50ac8dc12daabab4545ee1b2f868bb2c9e. Aggregate emitted object SHA-256 5cca3479a375857901d4f307fb006f25315ed08df6957afc6d0d64c097c2ccaf; actual object-build exit 0. WSL CPU 45; one process per input/boundary, nine interleaved timed observations per language per size, 162 timed total and 210 digest-validated calls including warmups and boundary controls. The scalar Adler-32 formula is identical, with bytes (seed + i*17) mod 256. The independent oracle uses zlib.adler32 only to compute expected output outside timing; timed peers do not call it. Seed123 is used for timed rows; empty/one-byte/255/256-byte controls use seed0 and seed255 as recorded. Prepared checksum excludes construction; complete task includes allocation/fill and checksum. The harness validates all input bytes before timing prepared rows and validates newly constructed task bytes outside the interval before releasing them. Verification and release are excluded from timing. One-process samples are descriptive, not independent process-level tail qualification.

| Bytes | Boundary | Simple p50 ms | C p50 ms | Rust p50 ms | Simple/C |
|---|---|---:|---:|---:|---:|
| 4,096 | Prepared | 0.0449 | 0.0158 | 0.0158 | 2.84 |
| 4,096 | Complete | 0.0995 | 0.0165 | 0.0177 | 6.03 |
| 262,144 | Prepared | 3.1082 | 1.0475 | 1.0467 | 2.97 |
| 262,144 | Complete | 6.7041 | 1.1465 | 1.1558 | 5.85 |
| 8,388,608 | Prepared | 87.5572 | 30.6944 | 30.7888 | 2.85 |
| 8,388,608 | Complete | 265.5362 | 36.3435 | 37.1352 | 7.31 |

Checksums at these timed sizes are 2904684650, 2909609443 and 1526250606 respectively. The emitted checksum loop retains rt_array_len and rt_bytes_u8_at; construction retains rt_array_set, length and bounds dispatch. The task/prepare separation isolates additional fill/storage costs without interpreting their difference as a precise causal fraction, because allocation, cache state and representation interact. This is the same packed-byte and verified-access problem observed in §8.9 and §8.11, not evidence for a different unchecked specialization or a claim that language semantics require the observed overhead.

Raw evidence retained host-local: C:/dev/wt-perf/a05-latest-p1-20261205/{provenance.txt,provenance.json,build.log,summary.txt,raw.tsv,checks.json,kernel.disasm.txt,measure.py} and C:/dev/wt-perf/a09-latest-p1-20261205/{timing.c,timing-tmpfs.sh,tmpfs-evidence/provenance.txt,tmpfs-evidence/result.sdn,tmpfs-evidence/results.tsv,tmpfs-evidence/oracle.tsv,tmpfs-evidence/kernel.disasm}. No rerun of the successful controls or product admission claim is required for this report.
### 8.15 Recorded A03 sieve and packed-byte storage diagnostics (2026-12-05)

**Historical native component only.** The retained Linux P1 and genuine
three-unit runtime composition from §8.8 compiled the exact A03 source
from `880dd45d91250eeda29a1de8088854350033256e` in 3.31 s;
source SHA-256
`0639f2ba7738fb15bc74672745d8041039c1465c6e5f0c8fbdd6aa53860ed1f7`,
object SHA-256
`3ef9f59f502f008a7e0b851a50e93081bf0a33c66108f3b63df5181081214701`.
The matched inclusive byte-array Eratosthenes algorithm is unchanged.
The construct/mark boundary includes bitmap allocation and initialization;
the prepared summary scans existing flags; task includes both.
Release and validation are outside timing; Simple returns a heap
summary tuple whereas C/Rust O3 return a value struct. Dense byte
references and generic Simple word-backed flags have equivalent values,
not identical physical representation.

All 243 timed observations (nine rotated samples for each
language/phase/size, one warmup, guest CPU46, one process per phase/size)
passed the independent Python slice-marked bitmap oracle. Every
constructed bitmap was checked byte-for-byte and all summary results
checked count, largest prime and digest. Untimed n=0/1/2/3/16/31/100
and Simple invalid-limit -1/10,000,001 controls passed.
For n=10,000,000 the exact oracle is 664,579 primes, last 9,999,991,
digest 790,830,398. Median ms:

| Inclusive limit | Phase | Simple | C | Rust |
|---:|---|---:|---:|---:|
| 10,000 | Allocate/mark | 0.1619 | 0.0059 | 0.0059 |
| | Prepared summary | 0.0867 | 0.0460 | 0.0407 |
| | Task | 0.2812 | 0.0634 | 0.0555 |
| 1,000,000 | Allocate/mark | 37.4452 | 3.2358 | 3.0249 |
| | Prepared summary | 9.7863 | 5.2346 | 4.7228 |
| | Task | 55.0074 | 9.2553 | 8.0389 |
| 10,000,000 | Allocate/mark | 1504.4282 | 39.4253 | 38.9342 |
| | Prepared summary | 98.4549 | 55.6034 | 46.7240 |
| | Task | 1574.2031 | 90.7772 | 82.6715 |

The largest marking phase is approximately 38× C, while the
sequential prepared summary is 1.77× C. Marking emits generic repeat,
array lengths, conditional bounds, checked byte reads and generic
stores. The representation and strided writes are candidates; the
individual causal cost of each call is not established.

**Separate hosted packed-byte diagnostic (not registered fixture).**
An external variant uses the existing packed-byte allocator
`rt_byte_array_new_len` plus raw-value `rt_array_fill_span` for
initial ones; the original marking loop and summary are unchanged.
Both Simple versions in one emitted object
(SHA-256 `251a05e529643d4fb73521b192867ce869130c5a667156fb63123a62063aecf8`)
were compared with the same C/Rust peers. All 324 timed observations
(nine rotated per four lanes/phase/size on CPU47; same controls and
full bitmap/summary oracle) verified actual packed versus generic flags.
Same-run medians in ms:

| Limit | Phase | Simple generic | Simple packed | C | Rust |
|---:|---|---:|---:|---:|---:|
| 10,000 | Allocate/mark | 0.1604 | 0.1627 | 0.0062 | 0.0062 |
| | Prepared summary | 0.0978 | 0.0976 | 0.0474 | 0.0408 |
| | Task | 0.2565 | 0.2856 | 0.0520 | 0.0473 |
| 1,000,000 | Allocate/mark | 35.5320 | 26.4355 | 2.9672 | 2.9936 |
| | Prepared summary | 12.3374 | 12.0005 | 5.9925 | 5.1477 |
| | Task | 45.4067 | 35.4002 | 7.9563 | 7.4253 |
| 10,000,000 | Allocate/mark | 1479.7215 | 313.7992 | 38.5026 | 36.6853 |
| | Prepared summary | 111.7480 | 108.0166 | 53.1799 | 47.4089 |
| | Task | 1569.0764 | 424.5732 | 92.3484 | 82.9697 |

The largest marking median is 78.8% lower and the task 72.9% lower;
the summary is close, supporting (not proving sole causality of)
the storage/strided-write locality hypothesis. The allocation and
initialization method also changed.

A separate memory observation used the same diagnostic object, three
independent fresh processes per layout, only one n=10,000,000 bitmap
per process, after marking and verified summary, no input oracle
buffer in the measured process. Linux `/proc/self/smaps_rollup`
current medians (KiB):

| Representation | RSS | PSS | Private clean + dirty |
|---|---:|---:|---:|
| Generic | 80,004 | 78,425 | 78,304 |
| Explicit packed | 11,680 | 10,064 | 9,944 |

Packed basis length is 10,000,001 bytes, generic byte-basis query -1.
These are process-current resident observations at the named state,
not lifetime peak, allocation capacity or exact component attribution.
The packed lane's process RSS is about one seventh of generic in
this control. Do not compare these with untouched short-lived M00.

**Separate ordinary checked-fill diagnostic.** Replacing the volatile
fill with explicit ordinary checked assignments of one after the same
packed allocator also passed 324 full-oracle timed observations,
CPU48, object SHA-256
`635d137b16f88bd9406f4efeeb3ef2b3854d208a34bc83d512d2029fdffd0d06`. Same-run n=10,000,000 medians in ms:

| Phase | Simple generic | Simple packed checked-fill | C | Rust |
|---|---:|---:|---:|---:|
| Allocate/mark | 1375.0903 | 435.1428 | 38.9807 | 37.1126 |
| Prepared summary | 100.2346 | 97.0099 | 51.9112 | 44.5484 |
| Task | 1443.8829 | 464.3406 | 87.3454 | 82.4674 |

At 1,000,000 marking is near tie (32.3159 vs 32.3287 ms);
at 10,000 packed checked-fill is slower (0.2589 vs 0.1639 ms).
This is size-dependent and not a universal improvement. No memory
measurement was repeated for this checked-fill version.

**Admission gap:** the measured bulk `rt_array_fill_span` is
deliberately volatile-store plus full fence and is used by
`std.common.crypto.secure_memory`. It also has raw-word compact/
packed semantics, invalid-handle, nonpositive count, out-of-range
termination and f64 mismatch contracts. The pure core has ordinary
`rt_array_fill`, not the hosted volatile/fenced span provider.
Do not emulate a secure wipe with nonvolatile stores. The packed
constructor has hosted/pure/interpreter source definitions and
ordinary indexed stores are supported, but a portable public typed
allocation facade and actual pure-provider native parity have not
been established. The existing
`scripts/check/check-simple-core-runtime-smoke.shs` builds and
validates the full pure runtime archive; no admitted retained archive
or bounded isolated provider route was found in this diagnostic.
No packed companion was registered or runtime/compiler source changed.
Keep generic A03 baseline; require separate provider/ABI proof and
secure-memory controls before any automatic selection.

Raw evidence: `C:/dev/wt-perf/a03-latest-p1-20261205/`, including
`tmpfs-evidence/`, `packed/`, `ordinary-packed/`, timing controllers,
bitmap oracle, actual objects, disassembly and memory snapshot raw
rows. Build and measurement used tmpfs; only small receipts were
persisted to the constrained host disk. Current release qualification
remains open.

### 8.16 Recorded A06 map and prepared slot-lookup diagnostic (2026-12-05)

**Historical native component.** The exact source
`4eddfc50ac8dc12daabab4545ee1b2f868bb2c9e`, SHA-256
`5199909f702ae30211ad90c1a32ad87d088a59d8bff17bd40297be0cac3bbdfe`,
compiled with the retained Linux P1 in 3.48 s to kernel SHA-256
`3a7c5c0b665db46631d1917d03fe86b1089a28eddf511dabbb8e77c18968888f`.
Genuine runtime composition as §8.8. C/Rust O3 use dense arrays
and Simple uses runtime-backed words, same matched probing algorithm.

The prepared companion invokes the exact emitted slot symbol against
a prepared table, stores all slot outputs and excludes table
construction and value digest; it is not the complete map task.
Complete original function includes allocation, fill/update/query
and final digest. Independent bitmask oracle verified 56,376,120
query slot indices, 1,998,072 insertion slot indices, 5,345,556
table cells and 177 complete-task tuples; 270 timed observations,
three processes × five samples per cell, WSL CPU45.
Median ms:

| Entries / Queries | Phase | Simple | C | Rust |
|---:|---|---:|---:|---:|
| 1,000 / 4,000 | Prepared slots | 0.1313 | 0.0326 | 0.0342 |
| | Complete task | 0.3756 | 0.0618 | 0.0474 |
| 10,000 / 40,000 | Prepared slots | 1.1701 | 0.2391 | 0.2639 |
| | Complete task | 4.3737 | 0.7453 | 0.6979 |
| 100,000 / 1,000,000 | Prepared slots | 46.8968 | 16.9920 | 12.6482 |
| | Complete task | 99.6456 | 20.0186 | 19.0005 |

Peers also emit dynamic division. Simple emits repeated lengths,
checked gets and tag extraction for sentinel/key short circuit,
including length used in modulo. A safe alias/effect and dense-storage
proof remains relevant; no unique division defect or blanket CSE
change is justified from this comparison. Current release qualification
remains open. Evidence:
`C:/dev/wt-perf/a06-latest-p1-20261205/` (summary/raw/checks,
independent oracle, provenance and emitted disassembly).

### 8.17 Recorded A12 owned allocation/traverse/release diagnostic (2026-12-05)

**Historical native diagnostic only.** Exact fixture from 4eddfc50ac8dc12daabab4545ee1b2f868bb2c9e, source SHA-256 c65cc8fc97ea1bdbdf1efb116d3a8b4bfcb8e674d456e69e3b7ce717f029cefb. The retained Linux P1 LLVM producer 0420ce10 (compiler SHA-256 765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b) built the actual source closure, including the genuine host-heap and runtime facade modules, with prod/standard object-only exit 0. Emitted aggregate SHA-256 927e5a12f2693a8b4a825b9ddb69b3c2a0cbab8430827780a6fa75968f652073. The first narrow runtime link correctly refused missing rt_is_interpreter_runtime; the next canonical three-unit composition resolved it but lacked rt_alloc/rt_free. The final link uses all 53 genuine retained core-c-bootstrap standalone objects from §19.4's runtime cache, no generated entry object and no substitute runtime; every SHA-256 matches the original warm-cache manifest. The resulting diagnostic executable SHA-256 is 03aa4da48017b09130cc3425d2956225910b83ec4aa0a89b4a4e18e98795009c.

The complete matched kernel allocates one sixteen-u32 record at a time, fills every element, consumes it into an exact modular digest and releases it before the next iteration. C uses malloc with the fixture's allocation escape barrier; Rust uses Vec.try_reserve_exact, black_box and drop. The Simple fixture rejects by-value/interpreter and ambient active/paused transient-array scope; the same linked artifact runs its actual witness mode before the non-witness timing lane. The witness distinctly checks a capacity increase for each record and restoration after release. All twelve witness invocations pass (eleven nonzero, 333,018 witnessed record lifetimes), and their before/after array capacity counter is 0 B. All timed Simple calls also restore the capacity baseline. This counter is owned runtime array-element capacity, not accumulated allocated bytes, total live heap, RSS, PSS or a lifetime memory peak; those quantities were not measured by this combined diagnostic harness.

WSL CPU 46, C/Rust O3, three independent processes × five interleaved timed calls per language and size (135 timed, 171 normal digest-validated calls including untimed controls/warmups, plus twelve witness calls). The independent Python integer oracle covers n=0,1,17 and the timed rows. The timing includes allocation/fill/traverse/release, not process launch or witness work. The Simple returned digest/support tuple is verified and freed outside the timed boundary.

| Records (16 u32 each) | Simple p50 ms | C p50 ms | Rust p50 ms | Simple/C |
|---|---:|---:|---:|---:|
| 1,000 | 0.7198 | 0.1152 | 0.1188 | 6.25 |
| 10,000 | 7.0698 | 1.1368 | 1.1041 | 6.22 |
| 100,000 | 66.6052 | 10.5569 | 11.2172 | 6.31 |

The actual emitted code includes one generic rt_array_repeat and sole-owner release wrapper per record, rt_array_set and checked length in the fill loop, typed u32 read and repeated length checks in the traversal loop, and fixed modular arithmetic. Witness-only capacity reads are gated off for the timed non-witness branch. There is no existing WSL perf executable in this environment, so the relative CPU cost of allocation/free versus traversal dispatch is not independently attributed by this measurement. Static call counts are not CPU samples. The same dense-storage and verified-invariant opportunities remain; do not discard bounds, alter allocation lifetime, or remove actual release work to win a benchmark.

Retained evidence: C:/dev/wt-perf/a12-latest-p1-20261205/{provenance.txt,provenance.json,build.log,summary.txt,raw.tsv,witness.tsv,oracle.json,alloc.disasm.txt,link-nonstandalone.log,link-canonical-three.log,measure-final-canonical.py}. Current release and standalone allocation-memory qualification remain open.

### 8.18 Recorded A14 blocked FP64 matrix diagnostic (2026-12-05)

**Historical native diagnostic only.** Same retained P1 native LLVM producer, prod/standard object-only route and genuine three-unit 0420ce10 runtime from §8.8. Exact matrix source from 1e87a80428bcfd58b283fcc7820335777eae52b3, SHA-256 33a4f946f75c631efa51211c1d916b953339193680cae6acdc83a438171de26c and bench SHA-256 0616121384e212f702a6d3f1ae865f618691736763eec4431c8bcf656044893c were independently matched to release 4723a4ae9a566b4fa36059bbf961e8abdaad6c99. Aggregate emitted object SHA-256 6ce3c73953b2eb0ff214b8605967fbb905ce9dd53113f469c85cd39770cd8b1f; actual object compilation exit 0 (approximately 3.34 s internal build-session landmark). C/Rust O3, C explicitly disables contraction/fast-math; the inputs are dyadic, so every product and sum is exactly representable. The independent integer oracle sums each cell and scales by 1/64; the harness checks all output cells bit-for-bit, as well as complete digest. Block width16, dimensions 17 (tail), 32,128 timed, and independent boundary controls 0,1,2,16. Timed cells use one process per dimension/phase, nine rotated calls per language (243 timed calls, 306 measured/warmup-or-control function invocations across all phases/languages); these are descriptive sample medians, not independent process-level qualification. WSL CPU49.

The matrix function itself constructs A/B/C and computes the blocked matrix; **compute+construction** is not a prepared-input pure matrix kernel. The separate prepared-digest phase consumes an already built matrix. Complete task includes construction, multiplication and digest. Allocation and construction appropriate to each phase are timed; byte/cell validation and output release are outside the interval. A/b/c element lifetimes are the actual fixture's, not separately measured memory. The result digest controls n17=914254697, n32=52531990, n128=460280814. All retained raw outputs pass; the single-process phase medians must not be subtracted to allocate causal cost or hide timing noise.

| Dimension | Boundary | Simple p50 ms | C p50 ms | Rust p50 ms |
|---|---|---:|---:|---:|
| 17 | Compute+construction | 0.1439 | 0.0040 | 0.0077 |
| 17 | Prepared digest | 0.0084 | 0.0016 | 0.0016 |
| 17 | Complete | 0.1577 | 0.0060 | 0.0099 |
| 32 | Compute+construction | 1.0157 | 0.0184 | 0.0425 |
| 32 | Prepared digest | 0.0295 | 0.0053 | 0.0054 |
| 32 | Complete | 0.9894 | 0.0364 | 0.0413 |
| 128 | Compute+construction | 68.8156 | 1.1518 | 2.5533 |
| 128 | Prepared digest | 0.5628 | 0.0923 | 0.1082 |
| 128 | Complete | 56.4995 | 1.0450 | 2.3709 |

The emitted matrix code uses the actual packed FP64 constructors (rt_array_new_with_cap_f64), typed push/get/set calls and strict scalar mulsd/addsd, yet each inner output update still passes through checked length and runtime getter/setter dispatch. The prepared digest's for-loop emits generic rt_array_get plus rt_value_as_float; the packed representation does not by itself remove all generic iteration overhead. C/Rust use direct dense loads/stores and mulpd/addpd across independent output columns, without FMA/reassociation. No FMA or reassociation is necessary for the oracle, and no benchmark-specific rewriting was used. The packed/ordinary storage distinction and charged provider/guard cost remain visible.

The existing fresh local byte-array proof is read-only and narrowly runtime-admitted, not a proof for mutable FP64 arrays. The source audit also found no admitted validated FP64 basis-access ABI and no packed-FP64 pure-Simple runtime provider; the CLI dimension bound is not a kernel-level proof. For direct-access/vectorization of this blocked kernel, prove final runtime ABI and packed storage stability, three distinct nonescaping arrays with no reallocation after the borrow, correct pointer/index/size bounds and overflow, no aliasing or mutation from callbacks, and a bounded lifetime ending before result escape. Preserve each output cell's accumulation order; vectorize across independent columns only where the target ABI and numeric policy allow it. Require positive native full-cell/digest controls, negative alias/mutation/reallocation/zero-trip and overflow cases, and final provider proof. Do not broaden the byte proof or remove required checks on this evidence. A14 dimension512 and current release qualification remain open.

Retained evidence: C:/dev/wt-perf/a14-latest-p1-20261205/{timing.c,timing-tmpfs.sh,tmpfs-evidence/provenance.txt,tmpfs-evidence/result.sdn,tmpfs-evidence/results.tsv,tmpfs-evidence/oracle.tsv,tmpfs-evidence/kernel.disasm,tmpfs-evidence/c.disasm,tmpfs-evidence/rust.disasm}. The current-source audit did not establish a safe existing mutable direct-access proof; no source optimization was accepted.
**Object-only follow-up (2026-12-06).** The verified but rejected exact `3be3083f` Stage-2 candidate (SHA-256 `d8bb13a0b0916711971208c3cea2474bbc2984f15163f8813e3e0060b227a985`) successfully emitted the same A14 fixture with LLVM `prod`/`standard`, x86-64 Linux, private source/cache and no bootstrap delegation/stub fallback. This is a diagnostic candidate, not a product admission. The previous `bab8430a` rejected candidate's exact A14 attempt had exited 132 (`SIGILL`) before artifact emission; this new attempt exited 0. Fixture kernel SHA-256 is unchanged (`33a4f946f75c631efa51211c1d916b953339193680cae6acdc83a438171de26c`), as is the bench entry (`0616121384e212f702a6d3f1ae865f618691736763eec4431c8bcf656044893c`). Emitted object SHA-256: `a16c02feaa99f065eb1ac11636b1b74dc8b89b7a6cb22a8d001029c115625423`.

| A14 ELF structural measure (same source) | Historical P1 | Rejected Stage-2 diagnostic |
|---|---:|---:|
| Complete aggregate object bytes | 6,264 | 7,104 |
| `matched_matmul_f64` symbol bytes | 1,047 | 1,667 |
| Digest symbol bytes | 168 | 211 |
| Static `rt_array_len` / bounds-failure relocations in matrix function | 4 / 4 | 4 / 4 |
| Static `rt_typed_f64_at` / setter relocations | 3 / 1 | 3 / 1 |
| Static F64 array construction / push relocations | 3 / 3 | 3 / 3 |

The increase is attributable to the generated guarded dense-array alternatives, not additional required crossings on every executed hot iteration. `3be3083f` `70.backend/backend/_MirToLlvm/core_codegen.spl` selects private `simple.dense.f64_at`, `f64_set`, and `array_len` helpers for runtime-origin calls on the supported hosted 64-bit targets when debug/XRay are off; `asm_constraints_helpers.spl` emits the inline tagged-handle, header-kind, packed-flag, index and data checks with the original runtime symbols as fallback. In the new actual object, the fast read path contains a direct `movsd` from the checked data/index, and the slow path retains the `rt_typed_f64_at` relocation. The matrix arithmetic still has scalar `mulsd`/`addsd`; there is no demonstrated reduction reassociation or SIMD matrix throughput gain. The extra conditional branches/header/data checks and register spills account for the larger emitted function. The inspected hosted C source's array publisher returns a HEAP-tagged registered handle and its selected F64 constructor uses packed flags; that is a source-level plausibility check, not proof of the missing candidate runtime capsule's identity or of fast-path execution.

At the inspected follow-up release `eda01420021ecf7e6bbc700496e35201997d949e`, these backend owners are unchanged from the emitted producer source. The helper activation conditions presently do not carry a provider-binding receipt. Do not infer that raw header layout, lifetime or ownership has been proved simply because target/ABI tags match. Further hoisting of repeated descriptor/layout guards belongs under existing `collection_fresh_array_loop.spl`/`collection_opt_core.spl` proof ownership; the present narrow fresh-byte length-hoist proof does not establish A14's nested-loop F64 allocation/push, read-only A/B and element-mutated C shapes. Require admitted exact provider identity, positive fresh-owned/nonescaping and shape-stability proof through loop exits, zero-trip/failure preservation, and actual emitted/runtime controls before reducing repeated guards; retain fallback and separate bounds behavior. No additional optimization was activated here.

No exact candidate runtime capsule was retained/admitted, so this object was **not linked or run**. Historical runtime substitution, elapsed execution, memory and release comparison are unavailable. Evidence: `C:/dev/wt-perf/a14-baseline-fixed-stage2-20261206/{src,run.sh,build-tmpfs.sh,provenance.txt,result.sdn,build.log,matmul.o,kernel.disasm,undefined.txt,compare.py,opcounts.py}`. This structural result does not supersede the earlier actual A14 execution measurements.

### 8.19 Recorded A10 fixed-subset JSON parser/task diagnostic (2026-12-05)

**Historical native diagnostic only.** Exact source from 1e87a80428bcfd58b283fcc7820335777eae52b3, kernel SHA-256 6dc12ba06bd76446e9e1bbd2450d0da47db4ec84aa491a00b252c91e47251ef5. Same retained Linux P1 LLVM producer 0420ce10 as §8.8 (compiler SHA-256 765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b), prod/standard emitted-object build exit 0, approximately 4.49 s internal session landmark. Aggregate object SHA-256 845273ce08159c4dd0281de89ffaef08d20f5dc966e6c4f3cfaa44e9f25dc8b8. Genuine three-unit hosted runtime composition from §8.8; C/Rust peers O3. The Simple CLI diagnostic links actual emitted application entry through a narrow C harness using the real runtime rt_set_args, not a current product executable.

The matched grammar is deliberately a fixed ordered JSON record-array subset: id, name, val, ok in that order, bounded nonnegative i32 numeric values, restricted ASCII name repertoire, Boolean true/false, whitespace as specified. The benchmark is not a result for a general JSON parser or a different data format. All 54 exact CLI controls pass (18 inputs per language, five valid and thirteen invalid), including malformed syntax, noncanonical/overflow numbers, reordered fields, invalid names, wrong types and trailing input. For generated inputs the independent Python json.loads oracle verifies exact source bytes and the complete flattened row vector (length, numeric/Boolean values and every name byte), not just a checksum. Timed task rows check every reproduced byte/field and the final digest; the prepared parser excludes generation and digest. Release and verification are outside the timing interval.

WSL CPU50; five rotated timed calls per language/boundary/size, one process per size/boundary (90 timed total, plus the warmup and small-input controls n0/n1). These medians are descriptive, not independent process-level tail qualification.

| Records | Input B | Boundary | Simple p50 ms | C p50 ms | Rust p50 ms |
|---|---:|---|---:|---:|---:|
| 100 | 4,719 | Prepared parser | 0.3350 | 0.0171 | 0.0074 |
| 100 | 4,719 | Complete generation/parse/digest | 0.7780 | 0.0425 | 0.0338 |
| 10,000 | 511,681 | Prepared parser | 31.1060 | 1.7944 | 0.6695 |
| 10,000 | 511,681 | Complete generation/parse/digest | 77.6377 | 4.0134 | 3.1556 |
| 100,000 | 5,316,781 | Prepared parser | 345.5990 | 23.2569 | 15.9694 |
| 100,000 | 5,316,781 | Complete generation/parse/digest | 869.1597 | 49.5633 | 42.3720 |

Exact timed-size digests are 769627623, 74634022 and 698929900; the largest flattened output contains 1,388,891 i64 cells. Emitted parsing retains static literal dispatch sites, repeated text length/byte access, array length/get, numeric tuple allocation and boxed output growth. Generation adds number formatting, string concatenation and row copying. These are concrete source/disassembly observations, not measured CPU-cost fractions.

A separate diagnostic linker wrapper around the actual rt_string_new_literal measured two 1,000-record parser calls: 17,501 calls each, including 5,500 length>1 calls; first observed 13 unique static pointer+length keys, warm observed zero new keys, and no handle changes in either. Full row/byte checks pass. The retained hosted runtime interns these literal handles: hot repeated lookup is not evidence that each call allocated. The current pure-core provider has different allocation behavior; do not generalize hosted interning to it or adopt unproven pointer identity/ownership assumptions. A safe optimization needs the existing ABI/binding and exact lifetime proof; no source change was justified here.

Raw evidence: C:/dev/wt-perf/a10-latest-p1-20261205/{timing.c,timing-tmpfs.sh,literal-probe.c,literal-probe.sh,literal-probe.log,tmpfs-evidence/results.tsv,tmpfs-evidence/oracle.tsv,tmpfs-evidence/cli-controls.tsv,tmpfs-evidence/kernel.disasm,tmpfs-evidence/json.o,tmpfs-evidence/build-console.log,tmpfs-evidence/timing.log,tmpfs-evidence/status.txt}. Current admission and general JSON/library qualification remain separate.
### 8.20 Checked typed-word indexing: measured boundary and activation gate (2026-12-06)

A02's retained LLVM P1 object (`0420ce10`, compiler SHA-256 `765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`, object `9cd262caba11e28b7ce337bff39d0368335d6a47d63910225f2c6157ae8778b3`) has two `rt_array_len` calls per loop iteration: the loop condition and the source index guard. The latter emits a conditional `__simple_intrinsic_bounds_check` failure call, followed by `rt_typed_words_u32_at`. These are observable distinct operations, not merely an instruction-count estimate.

**Actual semantic boundary.** A separate ordinary Simple index fixture compiled with the same retained P1 (object `1ec14af5977b766da3dbb8a16a399b88afda5197cbb5e714eaef6d7549f5b55e`) and linked the genuine three-unit `0420ce10` hosted runtime. 236 independently checked child invocations covered U8/U32/U64, word and packed arrays, empty and three-element arrays, valid zero/last values, negative and excessive indices including signed extremes, an untaken guarded read, and a local array copy grown before reading. For `[u32]` with three elements, index -1 terminates with exit 1 and `PANIC: bounds_check intrinsic index=-1 len=3\n` (LF on this Linux observer); the existing typed getter instead returns the last value, `4294967295`. At index 3 the source terminates and the existing getter returns zero. U64 exhibits the same strict source guard; U8 intentionally retains its existing negative-index/zero-on-OOB behavior. The conditional false path returns 17 without trapping. Growing a local copy returns the new element 99 and leaves the original input length unchanged. Therefore replacing strict indexing with the existing permissive getter, hoisting a pre-growth length, or evaluating a guard on an untaken path is incorrect.

The checked runtime leaf experiment appends diagnostic-only U32/U64 functions to the exact pinned hosted C translation unit (`runtime-0420ce10.tar` SHA-256 `05761d00b4b8c9ba0d0d4c6865d73c5eb21baafb20aee9b0206dd9b885a010e2`; modified native object `ff67e3118333e3dfaf305482dacc9c218e4692ba0072af1f0cb7c3b2a9d5001b`). It resolves the current array once, takes length from that same descriptor, tests the original signed index, calls the canonical failure owner on rejection, and otherwise applies the existing provider's word/raw-tag conversion. The old getter is unchanged. 308 child controls passed, including the original 236 and 72 explicit U32/U64 leaf comparisons against actual source-index execution (exit and complete stderr/stdout equal).

A fixed-count **C controller diagnostic**, not newly emitted Simple code, compares `len + signed guard + typed get` against the fused checked leaf using the same actual runtime arrays, A02 unsigned recurrence/input and sum/filter/count arithmetic. Both use the same already prepared element count; input allocation and postcheck are excluded; every timing checks the full result tuple and every input word is verified after the sample set. Clang 18.1.3 `-O3` controller, `-O2` runtime, Linux WSL CPU 53, 3 independent processes × 21 interleaved samples per representation/size/lane, 756 observations (no timing on wrong output):

| Elements | Representation | Separate guard/get p50 | Fused checked leaf p50 | Reduction |
|---:|---|---:|---:|---:|
| 4,096 | word-backed | 45.9 µs | 32.0 µs | 30.3% |
| 4,096 | packed u64 words | 39.8 µs | 28.0 µs | 29.6% |
| 65,536 | word-backed | 752.1 µs | 530.9 µs | 29.4% |
| 65,536 | packed u64 words | 683.7 µs | 468.3 µs | 31.5% |
| 2,097,152 | word-backed | 24.064 ms | 17.294 ms | 28.1% |
| 2,097,152 | packed u64 words | 23.301 ms | 16.289 ms | 30.1% |

The large cells have nonoverlapping observed ranges; smaller cells show scheduling variation. This is not a measured compiler-pass improvement, dense-u32 representation, or current product qualification. The remaining gap to the matched dense C/Rust lanes remains substantial. Do not relabel this as an unchecked or raw-pointer traversal win.

**Proposed production contract (not activated).** Reuse the existing typed-word runtime owner and `MirCallOrigin.Runtime` lowering. Introduce an explicitly versioned/provider-admitted strict U32/U64 read operation (illustrative names `rt_typed_words_u32_checked_at`, `rt_typed_words_u64_checked_at`); never change the meaning of the old permissive symbols. On each ordinary typed runtime-array access, resolve the array once, validate the original signed index against the current valid length, and preserve the exact provider's bound-failure event/exit and tag/packed-word decoding. A valid zero is not a rejection. Do not normalize a negative index in this strict operation. Do not touch U8 legacy lowering, foreign raw pointers, erased `Any`, tuple layout, GPU pointers, or array writes. The strict leaf must not publish a borrowed raw data pointer or cache length across calls, mutation, ownership transfer or growth. Provider families may differ in their handling of a mismatched representation; preserve their existing admissible input behavior, and fail closed for unproved foreign handles instead of importing a different family's layout. The canonical panic owner remains authoritative; if it unexpectedly returns, a rejecting leaf must not dereference the rejected index. Do not change either debug-visible bounds events or the interpreter contract to obtain a speed result.

At inspected release commit `eb846499c234847e8312ce8a9ab92f9ae12f072c`, the existing owners are `50.mir/_MirLoweringExpr/expr_dispatch.spl::emit_bounds_check_for_index` and typed runtime getter selection, `70.backend/backend/_MirToLlvm` runtime declaration/guard handling, existing Cranelift/runtime symbol specs, `src/runtime/runtime_native.c::rt_typed_words_read_at` plus typed wrappers, `runtime_core_intrinsics_impl.h` panic, pure `src/runtime/simple_core/core_array_ops.spl` typed getter/flags, and Rust seed `runtime/src/value/collections.rs`, runtime SFFI/codegen tables (including the seed's own inline typed-word paths). The pure getter rejects a byte-packed word representation, while the hosted getter can normalize byte storage; this is not authority to bypass either provider's typing or storage admission. The cold runtime selection and final symbol binding challenge in §8.7 still applies. Do not activate based only on symbol name or source digest; select when the actual runtime family and ABI version provide the strict contract, prove final binding and reject unsupported/overridden/foreign-provider selections. Keep the current separate guard/get for non-admitted targets and debug/diagnostic modes until equivalent events are established. A new symbol is an ABI change; provider registration, linker binding, interpreter behavior, and seed compatibility must be qualified independently rather than assumed from this hosted diagnostic.

**Acceptance and rollout.**

1. Native fixture `test/fixtures/compiler/typed_word_index_contract/{main,index_contract}.spl` and modern SSpec `test/02_integration/compiler/backend/typed_word_index_contract_native_spec.spl` capture ordinary source semantics: fresh child per panic, valid zero/last, no output on success, exact exit/message plus platform newline, U8 legacy behavior, copy-growth and untaken branch. The exact fixture compiled through the retained P1 and linked with the genuine hosted runtime and a narrow ordinary `rt_set_args` entry adapter; all 20 child contracts passed. Full SSpec execution with a newly admitted product is still required; it reports skipped rather than passing when a rebuilt pure-Simple producer is unavailable.
2. Add direct provider ABI acceptance rows for U32/U64, word-backed and packed values, high-bit U32/U64, empty and signed `INT64_MIN/MAX` rejected index, valid zero, negative, end and excessive index. Require exact panic channel/exit and no rejected-index dereference. Include representation rejection according to each provider, alias/value-copy growth, untaken read, invalid/foreign handle admission, debug/instrumentation parity, and both LLVM and Cranelift target modes. Existing legacy getter negative/OOB tests must still pass.
3. Before enabling lowering, test exact MIR/LLVM/Cranelift emission: one strict call for an admitted typed U32/U64 access; fallback retains signed guard plus old getter when capability is absent or binding changes. Use actual generated object/link map and binding receipts, not merely source names or a mocked optimizer. Run target-native child controls and compare current product A02 against the unoptimized artifact with identical input, output, baseline/cache state, code-size and build-cost accounting. The diagnostic leaf's 28–31% large-path reduction is a rationale to investigate, not a release performance budget. General invariant-load/raw-data optimization remains separate and requires ownership, alias, effect, dominance, zero-trip and final provider identity proof.

**Phase 1 hosted-provider implementation (2026-12-06).** `runtime_native.c` and `runtime.h` carry the strict internal C leaves only; the common compiler ABI tables/emitter remain unchanged. Both strict and permissive hosted word wrappers share slot extraction and tag decoding. The strict path resolves the descriptor once, checks the original signed index and does not read a rejected slot. The canonical C panic body is shared in `runtime_bounds_panic_private.h` by the intrinsic owner and hosted leaf; no cross-object intrinsic symbol dependency is introduced into `runtime_native.o`. The existing capsule input list tracks that private header. The canonical `rt_typed_words_hot_path_selfcheck.c` adds typed high-bit/zero, word/packed/byte-backed parity, growth, invalid-handle controls, 26 strict-leaf and two existing intrinsic-wrapper forked failures with exact stderr and exit 1. Its Linux case now links the genuine core intrinsic and legacy runtime TUs, not unresolved-symbol acceptance. The exact `59c602102a25d88b7f9118e01263ac4686bc1759` base plus staged provider sources compiled with Clang 18.1.3; full typed-word selfcheck passed, `ldd -r` reported no unresolved symbol. The old U32/U64/I64 getter text sections are byte-identical to the base at `-O2` (ELF object section comparison, not universal target equivalence).

An independent archive-link control caught an initial strong intrinsic reference that would have broken the monolithic core-C bootstrap capsule; the shared private panic body removes it. The existing capsule builder with the repaired exact runtime inputs compiled and passed its original **no-section-GC** `rt_string_free_selfcheck` link and run (`SELFCHECK PASSED (0 failures)`). The complete capsule then failed downstream `rt-transient-scope-object-cap-selfcheck-failed`, after 69 checks. An exact unmodified `59c60210` baseline capsule independently reproduced the same failure after 69 checks (baseline test `FAIL line=86 check=1`), so the capsule remains **unqualified**, with a preexisting blocker rather than a strict-leaf regression. Both diagnostic capsule builds used isolated source snapshots and local diagnostic Git identities; neither is a release capsule.

The same 756-observation fixed-count C controller on the staged **current hosted provider** measured word-backed p50 41.2→31.2 µs (4,096), 747.1→557.9 µs (65,536), 24.772→18.348 ms (2,097,152); packed u64 words 42.6→28.4 µs, 749.1→478.7 µs, 22.816→14.944 ms respectively. Large cells did not overlap; smaller cells are noisy. These are still C-controller leaf diagnostics, not compiler-emitted product A02. `runtime_native.c` SHA-256 `b2b3f0d2222c3c0abf71b5af8e81cd2ca6774ea0540193f4771373701ed9522d`; native object `b9ade9d1b4aaaff87c234a9d7dd359e35841d596cedffa3fc7ba62df7a73c974`. Receipts: `C:/dev/wt-perf/checked-word-provider-20261206-evidence/{overlay,runtime-base.tar,run-final.sh,provenance-final.txt,selfcheck-final.stdout,selfcheck-final.stderr,ldd-final.log,strict-u32-final.disasm,strict-u64-final.disasm,timing.c,timing-final.sh,timing-final-provenance.txt,results-final.tsv,compat-final.sh,compat-final.tsv,capsule2-input.txt,capsule2-failure.manifest,capsule2-rt_string_free_selfcheck.out,capsule-baseline-input.txt,capsule-baseline-failure.manifest,capsule-baseline-rt_string_free_selfcheck.out,capsule-baseline-rt_transient_scope_object_cap_selfcheck.out}`.

**Capability state:** hosted Linux C leaf component tested, other hosted targets unmeasured, pure freestanding and seed **not admitted** for strict leaves. `simple_core/core_array_ops.spl` has its own representation validation and no verified target-native strict failure owner in that composition. The Rust seed's existing permissive getter and panic owner remain untouched; both seed and pure routes keep the existing separate guard/get. No common compiler symbol registration or selection exists for these strict leaves; backend activation awaits genuine family-specific execution, canonical panic/ABI parity, final binding and current producer validation. The public language/API and U8 legacy behavior are unchanged.

Raw local reproducibility evidence (historical diagnostic, not a shipped benchmark receipt): `C:/dev/wt-perf/array-index-contract-p1-20261206/{src,hex.o,provenance.txt,kernel.disasm,control.c,control.sh,controls.tsv}`; `checked-leaf/{leaf.c,build.sh,provenance.txt,native.o,leaf.disasm,control.c,control.sh,controls.tsv,timing.c,timing.sh,results.tsv}`; `native-fixture/{src,hex.o,provenance.txt,entry.c,control.sh,fixture-controls.tsv}`. Current product provider parity, compiler activation, full SSpec execution, and full target qualification remain open.

## 9. JIT, loader and steady-work qualification

### 9.1 Warmup is an observed property

Record the full per-iteration series across multiple independent processes. Keep first-operation latency, tier-up work and sustained intervals visible. Declare a warmup budget and stability criterion in advance.

Research on VM warmup shows that deterministic microbenchmarks do not universally reach a stable peak state. If no stable interval is observed within the budget, report that outcome and the time series rather than discarding an arbitrary fixed prefix and declaring steady state. [E12]

Fresh-process repeat runs primarily warm OS/artifact caches. In-process repeats may warm JIT code, inline caches, allocator pools, providers and application caches. These are separate states even when an old report calls both “warm.”

### 9.2 Hotspot evidence

Use existing Spy/JIT/loader instrumentation in diagnostic runs to record:

- Interpreted, baseline-compiled and optimized execution counts.
- Compilation count, time and scratch-memory peak.
- Promotion/deoptimization and recompilation events.
- Native code-cache capacity, live bytes, eviction and fragmentation.
- Provider initialization and first-use work.
- Code executed by artifact/function identity, target ABI and generation.

Instrumentation must not be mandatory on the clean release hot path. A failed backend, unsupported instruction or demotion is recorded; a seed/foreign backend cannot silently supply a claimed pure-Simple result.

### 9.3 Shared optimization policy

Share immutable function identity, validated target facts, dependency/retention summaries, profile format, layout hints and evidence schemas with the pure-Simple linker and loader. Keep actual code transformation in existing MIR/backend owners. The linker owns section/symbol placement and relocation; the loader owns validation, admission, mapping and publication.

Loader optimization must not imply arbitrary rewriting of unverified native code during every startup. Start with prebuilt layout, direct mapping and cached validated metadata. Optional reoptimization requires the existing IR/code/version-lifetime machinery, explicit policy and a measured break-even benefit.

For a compilation cost `C` and saved work `Δt` per future operation, `C/Δt` is an exploratory break-even estimate when `Δt > 0`. Include contention, code-cache memory, deoptimization and uncertainty before using it as a promotion decision. Short M00/M10 invocations should not eagerly start a heavy optimization tier without evidence that it pays off.

### 9.4 Reporting comparisons

Use the same positive metric definition:

`time_ratio = Simple time / reference time`, where below 1 is faster.

If reporting speedup, label it explicitly as `reference time / Simple time`. Never use one column for both conventions. Compute comparisons only for matching fixture version, input, machine, mode and observation boundary.

Publish individual wins, ties, regressions and unavailable rows. A geometric mean can summarize a declared family of positive ratios, but it must not hide missing rows or combine binary bytes, memory bytes and milliseconds into a single opaque “overall” score. No claim of superiority on every CPU or workload follows from one aggregate.

### 9.5 Recorded historical interpreter/JIT route refusal (2026-12-05)

The actual retained published Windows RC71 Stage4 CLI (historical source 8d226d6a, SHA-256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f) executed the exact existing hot_call fixture from its pinned interp/JIT profiling harness, source SHA-256 ba925aa6470405e00cf882b428022a6d2ebe737e2b4cf9411a7ab817946a1014. The no-argv fixture uses 50,000 calls to the arithmetic step kernel with a changing runtime recurrence value; seed/count are fixture constants rather than externally supplied argv. This avoids rerunning the previously unsuccessful historical argv path. Separate fresh private projects, no seed/bootstrap delegation or stub fallback, explicit requested mode and execution-mode receipt enabled. The independent oracle is hot_jit=415519914 followed by LF.

| Request | Actual emitted receipt | Exit | Process wall (one observation) | Exact stdout |
|---|---|---:|---:|---|
| Interpreter, --interpret --no-jit | requested=interpreter actual=interpreter fallback=false | 0 | 10.183 s | Fail: 3,961 B including diagnostic output |
| JIT, --jit-threshold=10 | requested=jit actual=interpreter fallback=true | 0 | 10.115 s | Fail: 3,921 B including diagnostic output |

Both include the expected checksum line, but neither stdout matches the exact LF or CRLF output contract. The historical no-delegate CLI source routes source files to interpret_file and reports the executed interpreter selection. The JIT request explicitly fell back; there is no proof of generated machine-code execution, compilation/promotion, code-cache use or warm steady work. These singleton wall observations are not a JIT speed result or a current interpreter/JIT comparison. Do not relabel or normalize them as a passed performance row. No seed substitution or repeated same-source test was attempted.

Raw evidence: C:/dev/wt-perf/rc71-hot-call-jit-diagnostic-20261205/{results.json,hot_call.spl,control.py,interpreter/stdout.bin,interpreter/stderr.bin,jit/stdout.bin,jit/stderr.bin}. A source-matched admitted current runtime with actual native execution/tier and exact output receipts is still required.
## 10. Shared architecture and MDSOC ownership

### 10.1 Architecture

```mermaid
flowchart TD
  Source["Application imports and target profile"] --> Closure["Demand and initialization summaries"]
  Profile["Validated execution profiles"] --> Layout["Shared layout policy"]
  Closure --> Linker["Pure Simple linker"]
  Layout --> Linker
  Codegen["Existing MIR and backend providers"] --> Linker
  Linker --> Image["Native image or SMF and manifest"]
  Image --> Native["Native OS loader"]
  Image --> Smf["SMF or SimpleOS loader"]
  Native --> Entry["Minimal entry and invocation"]
  Smf --> Entry
  Entry --> App["Application and selected UI modules"]
  App --> Provider["Admitted optional capabilities"]
  Profile --> Codegen
```

The shared optimization logic belongs below application entry and above format/OS-specific mechanisms. There is no new all-purpose startup framework or a second linker graph.

### 10.2 Owner contracts

| Concern | Owner and responsibility | Dependency restriction |
|---|---|---|
| Entry ABI | Existing target entry/CRT adapter; stack, invocation source, required runtime invariants | No compiler, package, UI or project registry |
| Invocation | Borrowed token views and bounded root routing | No broad IO/SFFI hub or filesystem scan |
| Startup policy | Existing metadata and `StartupLaunchPlan` | Pure decisions; no OS loading side effects |
| Demand closure | Existing compiler runtime-feature/import/symbol/init summaries | No provider activation during analysis |
| Section GC and archive extraction | Existing pure-Simple linker owners | No duplicated per-launch graph discovery |
| Layout policy | Existing native layout solver and linker placement contract | Target facts and profiles, no platform syscalls |
| Format writers/relocations | ELF/PE/Mach-O/SMF target implementations | Shared semantic policy, format-specific correctness |
| Mapping/provider admission | Host/SMF/SimpleOS adapters | No general CLI option semantics |
| UI core | Shared geometry, state/events, focus, layout and draw contracts | No mandatory browser/GPU/compiler |
| Measurement | Existing benchmark/process owners and OS collectors | No production startup dependency |

Use current MDSOC capsule/manifest enforcement. Proposed logical names here must map to existing schemas and public import paths. No new frontend grammar is required.

### 10.3 Shared facts, not forced shared implementations

The common contract should carry:

- Artifact/function identity and revision.
- Entry/export/callback/reflection/interrupt roots.
- Required initialization effects and dependency order.
- ABI, pointer width, endianness and ISA requirements.
- Format segment alignment, supported runtime page sizes and mapping granularity.
- Emitted section sizes and relocations.
- Profile confidence, target provenance and workload coverage.
- Static/on-demand/resident placement and allowed capabilities.

Do not equate runtime page size, linker segment alignment, cache-line alignment and Windows allocation granularity. They are distinct values. A loader may support multiple runtime page sizes while an image is built with a compatible maximum alignment.

Incremental closure uses content/target/profile/compiler keys and visits changed nodes and dependents. Use linear worklist reachability where possible and stable O(n log n) ordering for large symbol sets. Keep expensive call-graph clustering, global devirtualization and profile processing outside the ordinary minimal build path unless measured costs are negligible.

## 11. Native entry, arguments and initialization design

### 11.1 Assembly stays at the ABI boundary

Reuse current per-target entry stubs. Assembly establishes required stack/alignment/register state, captures invocation pointers and transfers to a leaf startup function. Freestanding startup also establishes board/reset/vector and selected memory-section state.

Do not put general option parsing, metadata decoding, mapping or UI policy in assembly. Prefer allocation-free compiled Simple; retain a narrow C ABI bridge until the compiler supports the required entry/no-init contracts reliably.

Prove the selected entry in the emitted artifact. A source `_start` file that is not linked cannot improve launch. On macOS, do not assume normal `main` receives the raw kernel initial stack merely because an assembly file aliases labels. Preserve the actual dyld/CRT entry ABI; use conventional startup when a custom entry cannot be validated.

### 11.2 Borrowed invocation views

Extend the existing invocation boundary with a lifetime-aware native token view, not a new public primitive:

- POSIX: retain argc/argv pointers, inspect only demanded tokens, and avoid constructing an owning array for M00/M10 or root version/help.
- Windows: keep the wide command line and selected CRT-compatible quoting semantics. Use a tested bounded cursor or existing canonical parser; defer full normalization until required.
- SimpleOS: consume a validated invocation descriptor supplied by the loader.
- Freestanding: omit argv unless a boot descriptor, monitor or bounded serial interface is explicitly imported.

The Windows executable-name and argument quoting rules need a dedicated compatibility corpus; a POSIX-style whitespace split is insufficient. Microsoft's C startup documentation provides the reference behavior for a selected MSVC-compatible contract. MinGW and any alternate contract must be identified and tested independently. [E13]

Views cannot outlive their backing invocation or be retained by providers without ownership conversion. Conversion failures are typed errors. ASCII root flags can be checked without materializing all Unicode arguments.

### 11.3 Initialization tiers

| Tier | Contents | Activation |
|---|---|---|
| ABI-required | Required relocations, TLS/security/CRT invariants, stack and platform setup | Always where required |
| Entry leaf | Invocation access, bounded routing, direct output/exit as selected | Only capabilities demanded by the entry |
| Route core | Selected launch policy, minimal path/text/IO | On route selection |
| Required application closure | Semantically required initializers in dependency order | Before required use, including before main where semantics demand |
| Optional provider | Explicit resource acquisition and operation-table publication | First admitted use or declared prewarm |
| Diagnostics | Spy/XRay, detailed counters and allocation tracking | Diagnostic/instrumented composition |

The compiler can defer an initializer only when effect/dependency/lifetime semantics permit it. An initializer is not dead merely because no exported function is called. Foreign constructors with opaque effects stay conservative.

Thread-safe lazy initialization needs one publication owner, failure state and cycle handling. Do not call arbitrary callbacks while holding the loader lock. Preserve normal termination, required flush/finalizers, signal/console restoration and diagnostic startup-window invariants.

Apple's launch guidance identifies pre-main initializers and third-party dynamic dependencies as startup work. This supports auditing dependencies and initialization before spending effort on handwritten flag comparisons. It does not justify bypassing required initialization. [E14]

### 11.4 Ordinary output should have a small closure

M10 should import the ordinary print operation without retaining the compiler, entire SFFI registry, rich formatter, locale database or UI stack unless its semantics actually require them.

Use the existing print/IO owner to separate:

- Constant UTF-8 text plus a known newline.
- Small bounded integer formatting.
- General formatting/interpolation.
- Console/terminal-specific presentation.
- File/network/async capabilities.

Constant-format specialization can remove unused formatter branches while preserving errors and encoding. M30 can write prefix, argument and suffix from bounded views without constructing an intermediate concatenated string when the API and lifetime permit. Compare call batching and copying empirically; a tiny three-part greeting does not justify an elaborate IO subsystem.

Diagnostics must show whether an owning public API or hidden runtime conversion caused allocation. Zero allocations are a strict-profile goal, not a claim that every default string/IO API is already allocation-free.

### 11.5 CLI route policy

Root version/help and static command help should use build-generated bytes from the same authoritative command schema. They should not instantiate command implementations.

File/script arguments remain application arguments after the route boundary. Preserve `--`, value-consuming flags, empty strings, relative/absolute/drive/UNC paths, suffix ambiguity, symlinks and exit status. A file suffix is a classification hint, not executable-format validation.

Normal native launch uses the OS execution contract. Source execution loads the required source/runtime provider. SMF launch validates metadata and selects its existing loader. Build, check, package and Caret routes activate only their declared capabilities.

Basic app launch must not unexpectedly synchronize Git/SCV, traverse projects, rebuild code or update packages. The separate build-runner path retains its own locking and source-consistency policy.

## 12. Compiler and pure-Simple linker optimization

### 12.1 Exact demand closure

Start from application entry, external exports, callbacks/vtables, reflection/registry declarations, interrupts, retained initialization and requested diagnostics. Resolve required archive members and relocation edges; retain only semantically demanded sections and assets.

Separate declaration/re-export indexing from implementation activation. Importing a facade must not automatically root every implementation, but required module side effects still remain. Dynamic lookup needs explicit registry roots or conservative retention; do not silently remove dynamically reachable code.

Cache summaries by source content, compiler revision, target ABI, runtime family and profile. Explain missing-symbol ownership at the leaf owner instead of adding a global runtime archive to hide the problem.

The inspected ELF section-GC implementation is the starting owner for relocation reachability and unwind-related retention. Cross-format improvements should expose consistent decisions while preserving format-specific rules. [R7]

### 12.2 Correct and activate existing layout work

The source audit establishes useful machinery, together with concrete follow-up items:

1. Trace `solve_layout` and its writer to the final link path. Require actual emitted ordering evidence.
2. Replace fixed 4096-byte assumptions with explicit target/image layout policy and runtime-compatible alignment.
3. Use real emitted function/data sizes for final placement. MIR block-count estimates are planning estimates only.
4. Replace quadratic hotness/size sorts for substantial modules with a stable O(n log n) implementation; keep deterministic symbol-ID tie-breaking.
5. Reconcile the page-packing helper with the actual algorithm, including oversized functions, alignment, trampolines and branch range.
6. Cluster startup code together with the constants/metadata it touches, while preserving required permission boundaries.
7. Measure pages touched to useful output/frame and padding added, not just estimated page count.
8. Keep a low-cost deterministic layout when profiles are absent, stale or incompatible.

The inspected helper described as first-fit decreasing actually fills the current page and advances; the main solver does not invoke it. Treat that as a design/code reconciliation task, then choose the measured layout strategy. Do not assume a comment proves bin packing. [R8]

Apple explicitly advises fetching architectural page/cache facts instead of hardcoding Intel-era assumptions. The build-time layout must still obey the target executable format and all supported runtime page configurations. [E15]

Profile collection should cover help, file launch, common algorithms and first UI frame. A layout trained only on `--help` can harm other routes. Use holdout workloads, stable identities, compatible generations and explicit profile validity. Do not page-align every small function or group if the padding exceeds the saved faults.

### 12.3 Optimization priority table

| Priority | Change | Expected mechanism | Required guardrail |
|---|---|---|---|
| P0 | Narrow IO/runtime/UI imports | Smaller code/data/init closure | Exact symbol and initializer ownership |
| P0 | Correct archive extraction and section GC | Remove unreachable payload | Retain ABI, reflection, callbacks and interrupt roots |
| P0 | Remove accidental eager provider imports | Avoid pre-entry load/relocation/init | Explicit declared first-use path |
| P0 | Skip unused arg materialization/runtime services | Reduce startup work and transient memory | Lifetime and initialization correctness |
| P1 | Profile-informed code/data order | Reduce startup page touches and instruction misses | Target facts, emitted layout, multiple routes |
| P1 | Size-oriented codegen for cold code | Reduce file/code-cache footprint | Preserve hot-kernel performance |
| P1 | Capacity-aware buffers and shared constants | Reduce copies, allocations and dirty pages | Bounds, immutability and identity semantics |
| P1 | Selective inlining/devirtualization | Improve measured hot paths | Code growth, compile budget and fallback correctness |
| P2 | Safe ICF and generic sharing | Deduplicate equivalent code/data | Address identity, ABI and debug correctness |
| P2 | ThinLTO/PGO or equivalent provider | Cross-module optimization | Explicit release profile and measured build cost |
| P2 | Asset subsetting/on-demand cold-data compression | Reduce distribution and first-touch work | Required glyphs/features and decompression RAM disclosed |

GNU ld documents section collection and dependency-retention options. Microsoft documents COMDAT removal and warns that identical folding can merge addresses and complicate debugging. Apply flags through target/linker capability checks, not a universal list. [E16] [E17]

| Format/toolchain | Candidate mechanisms to evaluate |
|---|---|
| ELF | Function/data sections, section GC, hidden internal visibility, exact exports, appropriate `--as-needed`, safe folding, order/layout control |
| Mach-O | Dead stripping, exact exports, compatible dylib elimination, order files and separate symbols; sign the final artifact |
| PE/COFF | COMDAT/function packaging, `/OPT:REF`, safe `/OPT:ICF`, selective exports and separate PDB |
| Bare metal | Linker-script roots/KEEP, exact board sections, unused-section elimination, XIP and selective RAM placement |

Required constructor-only dependencies must not disappear under an overbroad “unused library” policy. Keep necessary unwind, TLS, relocations, CFG/CET/BTI/PAC, ASLR, stack protection, signatures and exception/fault paths. A no-unwind composition needs the existing proof/contract, including FFI interactions.

### 12.4 Heavy optimizers and backend neutrality

ThinLTO uses module summaries and supports incremental caching; it can inform Simple's summary/cache architecture and serve a selected LLVM release lane. It is not a reason to add LLVM work to a pure-Simple fast path that does not otherwise need it. Record link CPU time, wall time, peak memory and cache size. [E18]

BOLT's documented input scope is x86-64/AArch64 ELF, with symbol/relocation requirements. It is an optional research/reference lane for suitable large binaries, not the cross-platform solution for every CPU, OS or tiny firmware image. Reuse useful profile/layout ideas behind Simple's existing owners. [E19]

For algorithm bottlenecks, inspect bounds-check elimination, scalar replacement, boxing, copies, vectorization, aliasing, calls and allocation before adding global aggressive passes. Export optimization explanations through the existing diagnostic/LSP system. LLVM's structured optimization remarks are a useful reference for pass/decision evidence, not a mandatory runtime dependency. [E20]

## 13. Launch metadata, mapping and optional providers

### 13.1 Native and SMF paths

Reuse `SIMPLE_LAUNCH_V1`, `.launch_meta`, `StartupLaunchPlan`, existing segment plans and receipts. Version existing contracts compatibly; do not introduce a parallel metadata stream.

For a launch:

1. Resolve the requested artifact under target path semantics.
2. Open once where possible, establish identity/generation/length and read bounded required metadata.
3. Validate format, ISA/ABI, segment bounds, capabilities and required provenance.
4. Produce the pure launch plan.
5. Execute through the native OS loader or the validated SMF/SimpleOS mechanism.
6. Record actual mapping/read/provider behavior in diagnostic evidence.

Native ELF/PE/Mach-O executables should use normal OS process creation/loading. Do not read the full file, manually map it and jump merely to call the path “fast startup.”

SMF/read-only caches may use validated mapped views to avoid copies. Measure bounded read against mapping for small artifacts, mapping against first-touch cost, and mapping count/fragmentation. Use the actual page/granularity rules, not a universal 4 KiB assumption.

### 13.2 Identity, failure and prefetch

Prefer immutable artifact generations with atomic install and rollback. Cache validated metadata by content/generation plus ABI, profile and compiler/format compatibility. A path-only cache is insufficient after replacement or mutation.

Required security verification remains authoritative. Where install-time verification and protected immutable identity satisfy the product's trust contract, avoid redundant whole-file hashing on every launch. Otherwise perform the verification and report its cost.

Handle truncation, overflow, malformed metadata, permission failure and mapping faults. Expose buffered fallback as buffered loading, not mmap success. Keep handles/mappings alive for all borrowed views and executable references.

Prefetch is bounded and best-effort: startup index, hot code/data and needed first-frame assets only after cold-run evidence. It must not execute code or initialize providers. Include unused prefetch IO, memory pressure and first-touch cost in the comparison.

### 13.3 Provider state and placement

Use one existing capability/operation-table owner with a state equivalent to:

`unrequested → validating → loading → initializing → ready`, with explicit failure and cycle states.

Activation is single-flight. Verify ABI, target, dependency closure and artifact generation before publication. Preserve handles while functions/objects refer to them. Do not unload a live provider unless the existing generation/epoch/hot-swap lifetime protocol proves safety.

Placement is independent of API:

| Placement | Use |
|---|---|
| Static reachable | Minimal essentials, portable distributions, no-dynlib targets |
| Shared on demand | Hosted optional substantial features |
| Resident | Explicit SimpleOS/firmware service or function-table binding |
| Unsupported | Required mechanism is absent on that target |

An ordinary native import can load a DLL before main. MSVC delay-load support is one available mechanism; other supported toolchains may use explicit secure library activation. Do not call deferred entry points from loader initialization callbacks. [E21]

Avoid per-widget DLL fragmentation. Use a few coherent capability packages with exact export ownership. First-use delay remains visible as `T_feature_first_use`; moving the same pause from launch to first click does not make it disappear.

## 14. Canonical TUI/GUI profiles and UI measurements

### 14.1 One semantic stack per surface

Retain the same geometry, component identity, event, focus, clipping, state and draw contracts across tiny and full profiles. Existing immediate-mode TUI and bounded retained state can coexist as compatible views; do not force a retained GUI tree into a plain terminal app.

Migrate reusable Tiny primitives behind canonical owners and compatibility facades. Preserve existing Tiny component IDs and old embedded lanes. A tiny application imports ordinary selected modules; it must not receive a second independently behaving `TinyButton` API.

### 14.2 Selectable module graph

| Capability | Minimal CLI | Tiny TUI | Tiny GUI | Full/optional |
|---|---|---|---|---|
| Entry/argv/output | Only if used | Selected static | Selected static | Same contracts |
| Geometry/events/clipping | — | Selected static | Selected static | Shared |
| Focus/input/basic layout | — | If interactive | If interactive | Shared |
| Terminal cells/style/diff | — | Selected static | — | Same terminal owner |
| Draw commands/raster | — | Only if used | Selected static | Alternate renderers |
| Widgets | — | Only imported types | Only imported types | No global registry root by default |
| Fonts/text shaping | — | Required width/grapheme support | Selected glyphs/shaping | Full demanded repertoire |
| Window/input/presentation | — | Terminal adapter | One chosen platform adapter | Extra providers |
| GPU/Skia/media/web/editor/LSP | — | Explicit imports | Explicit imports | Demand-loaded or selected static |

A profile allowlist is permission to import capabilities, not a forced linked list. Dynamic widget lookup declares its registry root explicitly. An out-of-profile capability yields a useful compile-time reason path and an explicit profile-extension suggestion.

### 14.3 TUI implementation

Reuse terminal, style, layout, cell and widget owners. Keep ANSI/VT output independent of rich editor/browser dependencies. Terminfo, mouse extensions and advanced terminal protocols remain selectable where required.

Use bounded input decoding, reusable cell/dirty-run buffers, batched writes and sequential text traversal. Check whether repeated scalar indexing causes rescans. Preserve Unicode width/grapheme behavior for the declared repertoire; ASCII-only is an explicit constrained profile.

POSIX terminal mode/resize and Windows VT/console behavior need separate adapters. A pipe must not trigger alternate-screen/raw-mode setup. Restore terminal state on normal exit, errors and cancellation. Measure terminal-emulator rendering separately from bytes delivered to a pseudo-terminal.

### 14.4 GUI implementation

Reuse semantic state and draw contracts with one selected first-frame renderer/presentation adapter. For a simple interface, software rendering and small preselected fonts are candidates; full applications may legitimately require native/GPU/text services before useful readiness.

Keep draw buffers, clipping, layout and dirty regions reusable. Avoid full CSS/HTML parsing for code-defined UI, eager font discovery, loading every GPU backend to pick one, duplicate framebuffers, and retained diagnostic counters in strict release closure.

Preserve current child indexing, CSS buckets, visible-text and paint caching. Import accessibility, IME, complex shaping and native behavior whenever the profile's product semantics require them. Do not silently degrade those features to obtain a smaller screenshot.

### 14.5 UI fixtures

| ID | Fixture | Required observations |
|---|---|---|
| U01 | TUI one static text/box | Artifact closure, first bytes, actual terminal frame where observable |
| U02 | TUI list/input/focus | First useful frame, first key response, resize, diff writes, restoration |
| U03 | GUI label/button | Essential assets, first useful presented frame, click response |
| U04 | GUI list/input/scroll | Layout/paint work, memory, event latency, Unicode/input correctness |
| U05 | Representative full Caret TUI/GUI | Optional-provider first use, steady work and realistic application closure |
| U06 | Concurrent UI applications | Shared code/assets/services, private RAM and aggregate responsiveness |

Hold dimensions, fonts, glyph repertoire, visible widgets, DPI, theme and presentation semantics constant for matched comparisons. Report full readiness and first optional-feature latency alongside first frame.

### 14.6 External reference lessons

| Reference | Verified relevant characteristic | Design lesson |
|---|---|---|
| termbox2 | Terminal IO abstraction | Keep terminal mechanisms a small leaf [E22] |
| FTXUI | Separate screen, DOM/layout and component layers | Preserve module boundaries and equivalent fixture layers [E23] |
| microui | Fixed-memory immediate UI with caller-provided input/rendering | Bounded state and drawing contracts without a second application API [E24] |
| LVGL | Configurable embedded rendering/widgets and explicit display/memory requirements | Account for assets, working memory and framebuffer separately [E25] |

These are comparison/reference implementations, not new mandatory dependencies. LVGL's published minimum flash/RAM figures are not measured equivalent Simple application sizes. Build equivalent fixtures and report enabled features before making numerical comparisons.

## 15. Platform and CPU qualification

### 15.1 Target matrix

The rows below define intended qualification lanes. They do not certify that every listed combination already works.

| Target family | Entry/loading approach | Measurement and artifact audit | Specific acceptance conditions |
|---|---|---|---|
| Linux x86-64/AArch64/RISC-V64 and other existing triples | Normal ELF entry/CRT or validated minimal entry; native exec; existing SMF mapping | ELF headers/imports/relocations/maps, monotonic controller, perf counters and proc memory | Correct libc/ABI, page sizes, ISA baseline, provider imports and actual target execution |
| macOS arm64/x86-64 | Correct dyld/main ABI; signed final image and compatible providers | Mach-O load commands, dyld/VM evidence, Instruments where available | No raw-stack assumption at normal main; signing and runtime policy intact; native versus translated execution labeled |
| Windows x64/arm64 and supported x86 lanes | Native PE process creation, wide command line and proper CRT/TLS/security setup | PE imports/sections, native monotonic timing, ETW/WPA, working-set/private-commit collectors | MSVC and MinGW separately identified; correct quoting, long paths and loader behavior |
| FreeBSD | Its native ELF/CRT/loader and terminal APIs | ELF tools, native tracing, validated resource-usage collector | Native FreeBSD run before claims; no Linux syscall/loader assumptions |
| Other BSDs | OS-specific supported entry and loader | Per-OS native tools and collectors | Separate OpenBSD/NetBSD/DragonFly qualification; no inherited FreeBSD pass |
| Hosted SimpleOS | Existing guest/host-adapter process invocation | In-guest receipts plus host-service attribution | Actual guest artifact; filesystem authority and buffer/map distinction |
| Bare-metal SimpleOS with MMU | Board boot, kernel process loader, implemented VM services | Guest counters, hardware/valid emulator evidence | Correct permissions, file-backed capability, shared/private ownership |
| Bare-metal SimpleOS without MMU | Static/resident task composition | Flash/RAM/stack/boot measurements | Explicit isolation limits and no demand-paging claim |
| Freestanding without SimpleOS | Board crt0/reset and static image | Link map, flash payload, RAM, timer/GPIO ready evidence | No accidental OS/runtime/provider dependency |

### 15.2 32-bit and ISA coverage

Include supported x86-32, ARM/Thumb-32 and RISC-V32 targets alongside 64-bit counterparts. Determine actual triples from the existing target registry. Verify pointer truncation, integer helpers, alignment, calling convention, stack limits, relocations, TLS, atomics and branch ranges.

Portable scalar kernels form the common comparison. ISA-specialized SSE/AVX/NEON/SVE/RVV paths are separate capability-selected lanes. Record compile-time minimum ISA and runtime dispatch choice. A high-end host build must not silently require instructions missing from the advertised baseline.

Cross-compilation proves construction/linking, not execution correctness or performance. Emulation is useful for correctness and unsupported-hardware development; emulator timing is not native target performance.

Use separate support columns:

`source present → builds → links → executes correctly → structurally audited → performance measured → release qualified`.

A missing comparator or missing board does not turn a lane into a pass. Mobile/web can inherit the profile/evidence model in later work, but this plan does not claim unrestricted dynamic native code loading on those platforms.

## 16. SimpleOS and freestanding completion

### 16.1 SimpleOS capability levels

Reuse `src/os/kernel/loader/{app_registry,loader_api,dylib_registry,smf}.spl` and existing VFS/process/window services. Implement only gaps confirmed by source and executable tests.

| Level | Capability | Required evidence |
|---|---|---|
| S1 | Buffered artifact access/cache | Correct identity, bounds, lifecycle and explicit “buffered” receipt |
| S2 | Read-only file mapping | Page/offset/length contract, backing identity and permission behavior |
| S3 | Executable VM mapping | Validated segments/relocations, execute permission, cache synchronization and fault handling |
| S4 | Shared clean code/data pages | File identity+offset+generation keys, refcounts and private mutable state |
| S5 | Dynamic/resident provider admission | ABI/version/capability checks, safe binding/publication and lifetime |
| S6 | Shared UI/system services | IPC/shared-buffer semantics and system memory/cost attribution |
| S7 | Pressure/recovery | Reclaim advisory pages, preserve live mappings, typed failure and release on exit/update |

VFS read-ahead or an executable-byte cache is not proof of S2–S4. With no MMU, select static/resident composition and available MPU protection; do not expose a fake mmap/demand-paging success.

Hosted launch must read the actual filesystem artifact when that is its contract. Keep existing special resident/GOT dispatch confined to its declared bare-metal lane. Ordinary host ABI GOT/PIC machinery is a separate mechanism.

Window-manager hover prefetch may warm bounded metadata/pages, but must not activate an app or provider. Include shared renderer/compositor memory and IPC latency. Resident services are not in-process DLLs.

### 16.2 Firmware profiles

| Profile | Included | Omitted unless explicitly required |
|---|---|---|
| `bare-min` | Reset/vector, board requirements, app and essential intrinsics/fault path | Heap/GC, hosted IO, threads, UI, dynamic loader |
| `bare-cli` | bare-min plus bounded UART/monitor input/output | Filesystem, general shell and hosted argv |
| `bare-tui` | Selected canonical terminal/layout/widgets and static/reusable cells | Full editor/web/network and undeclared Unicode assets |
| `bare-gui` | Selected canonical state/draw/widgets, display/input adapter and font subset | Desktop frameworks, browser, general GPU/font discovery |
| `simpleos-bare-app` | Exact app closure bound to declared resident/kernel services | Duplicate kernel services or arbitrary host DLL ABI |

A firmware empty main needs a specified completion marker/fault/idle policy because there may be no process exit. Report reset-to-marker and image/memory separately from hosted launch-to-exit. Hello can use a real UART/display; semihosted IO must be labeled and not compared as hardware UART latency.

Use linker-script ownership for vectors, startup, hot/cold text, RO assets, data load image, BSS, noinit, stacks, optional heap and device regions. Preserve required roots and interrupt ABI helpers. No blanket skipping of BSS/data initialization.

Place constants/assets in flash/XIP where supported; copy only selected hot code/data when measured. Validate noinit state before use. Include flash latency, alignment and instruction-cache behavior.

### 16.3 Memory equations and UI buffers

Report:

`flash_load = executable code + read-only data/assets + initialized-data load image + mandatory image metadata`.

`reserved_RAM = initialized data + BSS + explicit pools/framebuffers + reserved stacks + reserved heap`.

Also measure peak stack/heap/live use; reservation is not usage. Board/vendor firmware and SimpleOS kernel/services are separately itemized and included in a complete system total.

For RGB565, a 320 × 240 full frame is **153,600 bytes**; a 320 × 16 strip is **10,240 bytes**, before alignment, metadata, additional buffers and driver requirements. These values are arithmetic, not measured Simple memory. Strip rendering cannot replace a full framebuffer where the display controller requires one.

Noalloc profiles use caller-owned buffers/pools, checked capacity arithmetic and explicit overflow outcomes. Validate transitive allocation and runtime helpers rather than trusting the profile name.

## 17. Evidence contract and result presentation

### 17.1 Extend current receipts

Do not create an unrelated benchmark database or mandatory background service. Reuse current admission, artifact identity, SDN receipts and SSpec/SPipe output owners, with a versioned schema extension.

Each measurement binds:

| Category | Required fields |
|---|---|
| Source/build identity | Commit, tree, dirty/sealed source identity, compiler/runtime/linker hashes, backend, flags, runtime family |
| Artifact | Exact path identity, digest, executable format, target, entry, required and optional closure |
| Fixture | ID/version, semantic mode, input digest/generator, argv and expected output/exit |
| Platform | OS/build, CPU model/features, pointer width, page/cache facts, host/guest/emulator, power/thermal context |
| State | Process freshness, artifact cache, persistent cache, provider state, working directory/environment policy |
| Timing | Clock/source, milestones, raw samples, repetitions, warmups, invalidation policy and intervals |
| Memory | Metric name, API, units, lifecycle/observation point, validity and sampled/peak distinction |
| Execution | Output/exit result, provider/backend selection, JIT promotion/demotion, fallback status |
| Storage | Artifact/dependency/package/scratch/cache bytes, counts and unique-identity rules |
| Result status | Complete, failed, unavailable, unsupported, invalid or unmeasured with reason; map compatibly to current enums |

An execution can be correct while a memory collector is unavailable. Preserve per-metric status so one valid number does not imply that every column was measured.

### 17.2 Illustrative logical receipt

This is a proposed field contract, not a claim that this exact SDN syntax or schema is already accepted:

```sdn
benchmark:
  schema: "extend-current-perf-receipt"
  fixture: "M30-argument-greeting"
  fixture_version: 1
  execution_mode: "native-aot"
  application_args: ["World"]
  expected_stdout_utf8: "Hello World\n"
  expected_stderr_utf8: ""
  expected_exit_code: 0

  provenance:
    commit: "<actual-source-commit>"
    artifact_digest: "<actual-artifact-digest>"
    compiler_digest: "<actual-compiler-digest>"
    target: "<actual-target-triple>"
    fallback_used: false

  state:
    process: "fresh"
    artifact_cache: "warm"
    persistent_code_cache: "not-applicable"
    shell: "none"

  measurements:
    status: "unmeasured"
    output_latency_us: null
    complete_latency_us: null
    peak_memory:
      status: "unmeasured"
      metric: "<platform-specific-metric>"
      collector: "<collector-and-version>"
      coverage: "<lifecycle-or-sampled>"
      bytes: null

  storage:
    executable_bytes: null
    required_deployment_bytes: null
    optional_installed_bytes: null
    debug_symbols_bytes: null
```

Unknown values remain absent/null with a reason. A measured zero is valid for zero output bytes or zero owned allocations; missing latency/RAM cannot be encoded as a successful zero.

### 17.3 Report layout

Use separate tables so no metric is disguised:

**Minimal applications**

| Fixture | Mode/target | Executable B | Required closure B | Warm useful-output p50/p95 | Complete p50/p95 | Peak metric and B | Status |
|---|---|---:|---:|---|---|---|---|
| M00 | pending qualification | — | — | N/A | — | — | Unmeasured |
| M10 | pending qualification | — | — | — | — | — | Unmeasured |
| M20 | pending qualification | — | — | N/A | — | — | Unmeasured |
| M30 | pending qualification | — | — | — | — | — | Unmeasured |

**Algorithms**

| Fixture/input | Semantic lane | First task | Kernel ns/op or throughput | Warmup/stability | Peak/live memory | Correctness | Ratio |
|---|---|---|---|---|---|---|---|
| A01–A16 | defined per manifest | — | — | Unobserved | — | Not run | — |

**UI and deployment**

| Fixture | First useful frame | First input | First optional feature | Installed union | Private/proportional memory | Presentation evidence |
|---|---|---|---|---|---|---|
| U01–U06 | — | — | — | — | — | Not run |

Attach raw samples, exact invocations, build/link/import manifests, collector versions and reason chains. Visual plots of warmup/scaling can be generated from real results later; no illustrative chart should look like measured performance.

## 18. Acceptance gates and engineering budgets

### 18.1 Hard gates first

| Gate | Required condition |
|---|---|
| Correctness | Exact output/exit or workload oracle passes; no admitted speed result on wrong work |
| Provenance | The measured artifact matches the recorded compiler/runtime/target and no forbidden substitution occurred |
| Measurement validity | Collector/clock work; missing data is explicit; no shell/build work hidden in direct-startup rows |
| Minimal closure | No undeclared compiler/UI/network/project/provider activation in M00–M30 |
| Invocation | Correct Windows/POSIX/guest argument semantics and lifetime |
| Initialization | Required order/effects/security/teardown preserved |
| UI equivalence | Stable contracts, required accessibility/text/input and useful-frame semantics |
| Target execution | Actual target executed; cross-link-only and emulated evidence labeled |
| Build stability | Phase 3/4, native/debug/XRay and relevant SFFI paths remain correct |

Zero owned allocations on minimal Stage-0 and selected noalloc fixtures is a testable target. Do not equate it with “the OS/CRT allocated no memory.”

### 18.2 Baseline-relative regression policy

Ratify thresholds after measuring each stable target lane:

- Size is deterministic for a fixed reproducible composition; investigate any unaccounted increase in required closure.
- Startup/algorithm regression gates should exceed both a declared practical tolerance and observed statistical uncertainty. An initial **5%** review threshold is reasonable as a proposal, but near-zero timings also need a declared absolute tolerance.
- Memory uses named metrics and target-specific variability. Use absolute page/byte deltas as well as percentages; a 1-page change can dominate a tiny fixture.
- Default-build compile/link time and peak memory get a separate review gate, initially around **5%** on controlled lanes.
- Heavy release optimizations report their build-time/memory cost explicitly instead of being charged to the fast development default.

Do not compensate a serious correctness, memory or tail-latency regression with a favorable summed score. Accept tradeoffs per product profile and publish all four axes.

### 18.3 Retained aspirational budgets

These are research goals inherited/refined from the preceding plan, not measured facts or universal limits:

| Profile | Starting aspiration | Qualification rule |
|---|---|---|
| Minimal native Hello/argv | Approximately ≤64 KiB app-owned stripped artifact where target format/runtime policy permits | Report signed and complete deployment size; replace with a justified target-specific envelope after baseline |
| Stage-0 help/version | No heavy providers, owned heap allocation or project traversal; representative warm Linux median around ≤2 ms if feasible | Use the measured native OS/CRT floor and direct-launch controller |
| Tiny TUI | Roughly 128–256 KiB app artifact and ≤10 ms warm first useful output on a representative host | Equivalent features and terminal boundary fixed |
| Tiny GUI | Roughly 256–512 KiB essential app/assets and ≤50 ms warm useful frame on a representative desktop | Required platform frameworks/services disclosed |
| Bare-min | Roughly 4–16 KiB flash for a simple selected board/noalloc fixture | Mandatory board/runtime image separated and included in total |
| Bare GUI | Roughly 128–256 KiB code/essential assets for bounded widgets | Framebuffer, stack/pools and board support counted separately |
| Full application | Seek ≥25% reduction in required app-owned size or useful startup time | No material hidden regression in the other axes; same functionality |

No universal RSS target is imposed before an honest measurement floor exists. Establish per-platform budgets for M00 peak memory, M10/M30 increments, persistent live memory and JIT code-cache growth. This is more actionable than assigning one “RAM size” target to Linux PSS, Windows commit and macOS footprint.

For algorithms, aim first for correctness and removal of concrete bottlenecks. Then compare with C/Rust/Go/Bun by workload and mode. A goal to outperform Bun is evaluated on supported matched rows; it is not a promise across all algorithms or unsupported CPUs.

## 19. Implementation roadmap and experiment order

### 19.1 Work packages

| Step | Deliverable / existing owners | Exit evidence |
|---|---|---|
| **0 — Freeze evidence** | Pin source/artifacts; inventory entry, imports, initializers, modes and existing receipts | No mixed seed/native labels; current library/link policy reconciled |
| **1 — Repair measurement** | Extend existing performance/process harness owners with direct launch, monotonic timestamps, typed memory and exact-byte validation | Native controls, missing-tool/API tests, short-process/argv/output tests pass |
| **2 — Add M00–M30** | Reuse startup/perf fixture hierarchy and reference-language adapters | Independent artifacts and complete size/startup/memory rows on first host |
| **3 — Reduce minimal closure** | Startup, CLI, IO, CRT, runtime/provider and linker owners | Explain every retained module; no accidental heavy imports/init; argument/output parity |
| **4 — Validate mapping/providers** | Existing launch-plan/SMF/host adapters | Correct source identity, actual map/read receipts, first-use and failure behavior |
| **5 — Fix layout path** | Existing native layout solver plus pure-Simple format writers | Actual size/order/page policy, scalable deterministic sorting, emitted-layout evidence |
| **6 — Add common algorithms** | Existing cross-language and interp/JIT fixture owners | Matched semantics/oracles, kernel/task boundaries, size ladder and warmup series |
| **7 — Optimize measured kernels** | Existing MIR/backends/runtime/collections/text owners | Explainable per-workload improvements with memory/code-size/build-cost deltas |
| **8 — Canonicalize TUI/GUI profiles** | Existing TUI/Tiny/GUI/Engine2D owners | Same public semantics; strict closure; first useful frame/input and optional providers |
| **9 — Complete targets** | Platform/OS/board adapters | Linux/macOS/Windows/FreeBSD first, then each supported 32-bit/RISC-V/BSD/SimpleOS/board lane |
| **10 — Productize** | Release/package, build runner, LSP/MCP and documentation owners | Reproducible manifests, measured budgets, atomic install/rollback and explicit support matrix |

Parallelize platform collectors and fixtures after the shared metric/argv contract is fixed. Parallelize TUI/GUI changes only after shared semantic ownership is agreed. Keep bootstrap migration separate from application optimization unless emitted artifacts prove a shared dependency must change.

### 19.2 First experiment sequence

1. Build M00–M30 from the same admitted compiler/profile.
2. Run correctness, artifact/import/init inspection and direct warm lifecycle timing.
3. Establish valid peak-memory collection and diagnostic held companions.
4. Compare M10 ordinary output with its leaf-output companion.
5. Compare owning versus borrowed argv where available.
6. Remove one confirmed unexpected import/initializer or eager dependency.
7. Rebuild and compare all four metrics with the same harness and controls.
8. Add A01/A02/A04/A07/A08/A11 to catch steady-work and memory regressions.
9. Evaluate layout, size-codegen and optional PGO independently before combining them.
10. Re-run representative UI and broader algorithms before release acceptance.

An ablation table records each change alone, then selected combinations. Keep the previous artifact/profile as rollback. A smaller executable with worse first interaction or greater live memory is a tradeoff to explain, not an unconditional improvement.

### 19.3 Harness validation cases

The harness itself needs meaningful tests because invalid evidence can drive wrong optimization:

- Correct and deliberately wrong output, nonzero/signaled exit, stderr separation and output truncation.
- Empty/spaced/Unicode arguments and target-specific quoting.
- Missing executable, unavailable collector, failed memory API and zero legitimate counters.
- Known native empty control, an intentional delay control and a touched-memory allocation control.
- Child shorter than polling interval; sampled-versus-lifetime memory status.
- Output before exit and delayed flush, proving milestone separation.
- Timeout/cancellation cleanup including child processes.
- Clock/unit conversion and process identity/digest association.
- Cold/path-cache labeling and preparation outside the timed region.
- Seed/fallback/backend-demotion rejection and no stale prior-run report reuse.

Do not add artificial delay or allocation to the real minimal fixture merely to make a collector test pass.

### 19.4 Recorded fresh-app warm-library build diagnostics (2026-12-05)

**Diagnostic only; current release acceptance remains open.** The existing #13976 acceptance harness requires an admitted Phase 3/4 compiler and distinct prime/fresh application projects with a shared parser-CAS STORE/HIT identity for the unchanged library; it does not prove native user-library object reuse. The following two independent experiments used the retained Linux x86-64 P1 handoff (workflow 47112955590, source 0420ce10fabb92ca4660f73a8b7b8132feb39ee1, compiler SHA-256 765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b), not an admitted current release. The hosted runtime archive SHA-256 was 05761d00b4b8c9ba0d0d4c6865d73c5eb21baafb20aee9b0206dd9b885a010e2, with its matching provider/SDK header archive recorded in the provenance. WSL/Linux host execution and direct monotonic process compile-to-completion measurements, one run per row; no percentile, steady compile rate or current release superiority is inferred.

Each Simple project has src/main.spl printing its distinct label (prime/fresh), then src/greeting.spl's original string. Application output starts absent; both bytes and exit status pass, with zero stderr. The greeting content SHA-256 is 16cda57ea51aed5030bc9b5538557c9dc6f0205d078a9df63730494b67eba044. Both experiments hold producer, LLVM backend, target x86_64-unknown-linux-gnu, hosted runtime composition core-c-bootstrap and one compiler thread fixed. C (clang -O2, two translation units) and Rust (rustc -C opt-level=3, one module import) are ordinary direct-build controls with identical fresh output, not measured warm-library-object lanes. Go was unavailable on this WSL host.

| Experiment | Build wall | Executable bytes | Actual cache evidence |
|---|---:|---:|---|
| Distinct project, Simple prime | 56.542 s | 56,248 | 53 runtime objects compiled; application modules rebuilt |
| Distinct project, Simple fresh | 4.862 s | 56,248 | 53 runtime cache entries HIT; application parser/HIR/native objects miss |
| C fresh | 0.313 s | 16,072 | Direct ordinary build; no shared application-object cache claim |
| Rust fresh | 0.646 s | 4,492,600 | Direct ordinary build; default artifact policy |
| Same private project/cache, Simple prime (runtime already warm) | 5.484 s | 56,248 | 53 runtime entries HIT; both app modules compiled |
| Same project, edited app and distinct fresh output | 41.370 s | 56,248 | 53 runtime entries HIT; unchanged greeting **regenerated**, not admitted cache reuse |

Runtime cache directory key 26522dfdc1c0a93a5fcf84d6a293fb4004ebc613 remained identical in both fresh runs. All 54 on-disk .o files in the 56-file cache manifest retained their exact bytes between prime/fresh and through the fresh invocation; only .last-use changes. The runtime trace reports 53 cache entries; the manifest also includes simple_entry.o (entry compilation is reported separately) and is not a separate compile-count claim. No exact final executable restore occurred. Both experiments produced the same prime ELF SHA-256 a8af81a0f97e5dd1f6464c33db0ce3aa4672021f4f9b4745877a7fbd144a79dd and fresh ELF SHA-256 7d5e8279d5022b76c3cd1e7a00e1fc4bc1920e871c47f958a87d7657ac4100af.

**Time evidence, not guessed attribution.** In the first fresh build, the internal build-session clock reports source load 450–457 ms, parse 457–549 ms, HIR 549–597 ms, MIR lowering 597–990 ms, MIR optimization 990–991 ms, native compile progress 999–3053 ms (2054 ms), and link progress 3054–3587 ms (533 ms, includes runtime cache, generated entry and final link). Full process wall is 4861.5 ms; the residual ~1274.5 ms relative to the final session clock is not assigned to a particular phase because the clocks do not share a proven start/end anchor. The edited same-project build reports native compile 1080–39498 ms (38.418 s) and link 39499–40174 ms (675 ms); its much slower compile is a single slow observation without per-tool timing, not a diagnosed stable regression. Current merged #14270 changes LLVM tool capability/version memo, runtime cache, native link and producer fingerprint owners; #14196 changes warm receipts/worker I/O/single-flight and negative dependency handling. Neither was in the historical P1 build, and the measurements do not establish their benefit.

**The warm-user-library gate did not pass.** Both distinct-project and same-project logs have zero shared parser-CAS events; the fresh frontend reports hits=0 misses=2 parses=2, and the HIR cache also misses both. The #13976 environment/authority contract was supplied but no exact parser rejection reason was emitted. The current parser's shared-CAS gate validates logical portable path, exact source row/hash, source bytes, target/parser/feature identity, directory admission and cache policy. An absolute SCV snapshot path alone does not prove refusal because the owner maps a unique /src/ suffix. Do not weaken these checks to manufacture a hit. In the distinct-project lane, private app/IR/object caches are intentionally fresh; it cannot show native application-library-object reuse.

In the same-project experiment the unchanged library .o path (aot-0b365aa9092951990daa69271559ddb6047628797cff95b8379a87bfda195dab.o) and SHA-256 c54edd0d276af1a05bec0018efc50d74966546c393edea90ef59d72d4e975e08 are unchanged. Nevertheless, both modules report native cache cached=0, two attempted native compilations, and the greeting capsule receipt changed. Retained native-module-witness-shadow-v1.receipt explicitly states matches=0, mismatches=2, module=greeting reason=witness-mismatch. The two retained build_cache.sdn greeting rows differ in SCV physical revision path and the last (configuration) witness digest (87138d5db33b9c1942b0eb87505497418764bd49fb452aa25db09aa7b8b47222 → 0a479b92cffdaccb21169c19de47c699b0da9282405f19a3648c9bab64b802af); library source, MIR, dependency, resolution, cross-layout, interface, output path and object bytes match. The existing cache owner already rebases an unambiguous old SCV physical path to the current path while retaining full witness and artifact checks; this receipt proves a witness mismatch, not a missing old path. The base cache scope and native provider-identity receipt are unchanged. The config digest covers compiler, target, backend/optimization/release/symbols, full frozen storage identity, environment, target policy, provider and emitter. Individual configuration projections were not retained, so the exact subfield cause is still unproved; in particular a full storage identity is closure-sensitive, but this is not evidence that it alone changed.

Merged #14405 adds a bounded field-category detail to the existing mismatch receipt without changing admission equality, source or capsule checks. Its exact production helper executed 16 native P1 diagnostic controls, including the retained greeting pair (configuration) and malformed/unknown frames; current integrated SSpec is pending. It does not prove a cache hit or authorize removing any config field. Follow-up acceptance must prove (1) unchanged logical library source and validated content, (2) exact executable producer/config/provider and relevant storage layout, (3) final dependency/resolution/macro/aspect/initializer and optimization/LTO provenance, (4) complete object/sidecar digest and source authority, (5) actual greeting native-cache match and one app compile with both fresh output and correct semantics. Changed source/dependency/layout/ABI/environment, missing or forged receipt, ambiguous path and override must miss. First capture the individual projected mismatch digests or typed reason without raw environment/config contents. Keep library object reuse safe across revisions; no global storage-fingerprint removal, stale path reuse, or speculative cache acceptance. The 500 ms fresh-app/warm-library target remains unqualified; even the runtime-warm-only first result is 9.72× the target.

**M10 companion and argv closure.** The actual hosted P1 Linux M10 leaf-output companion compared against ordinary M10 retains exact Hello World LF bytes and successful exit; writing to /dev/full fails with exit 1. Ordinary executable 84,032 B (SHA-256 483f9a9b0542933aac47eca6a1ed334d4a116ed2012a94b48e29377ec5cbef59); leaf executable 83,192 B (SHA-256 eba9c27e29d7eb5a9d170a99c2ee9e2dfdb3c81750660683705130369f055c38), 840 B smaller, including 112 B less .text. Both retain identical loader imports (libc.so.6, ld-linux-x86-64.so.2, libm.so.6), .bss 533,505 B, allocator guard, enum table and renderer startup check. Current ordinary output is already routed through the leaf owner, so this historical companion does not establish a remaining current formatter defect. A borrowed-argv M30 companion was not available: the public API materializes owned strings and the runtime getter copies the argument, so a new lifetime-aware borrowed contract is required instead of an unsafe cast. These are diagnostic artifacts, not current-release size qualification.

Retained raw evidence (host-local, not release artifacts): C:/dev/wt-perf/linux-warm-library-p1-diagnostic-20261205/{compare.py,provenance.json,receipts.json,prime.build.log,fresh.build.log,shared/runtime}, C:/dev/wt-perf/linux-warm-library-same-project-p1-20261205/{compare.py,receipts.json,retained-cache,retained-storage-cache,prime.build.log,fresh.build.log}, C:/dev/wt-perf/native-witness-mismatch-diagnostics-20261205/{result.json,inputs.json,build.log}, and C:/dev/wt-perf/linux-marker-leaf-1205/{check.log,check.py}. The historical artifacts and actual receipts are retained; no same-source rerun is required for this report.
#### 19.4.1 Follow-up: separate acquired SCV authority from per-object semantic identity (2026-12-06)

The historical same-project receipts now identify a sufficient source-level
contributor to the observed `configuration` mismatch. The two retained
`retained-storage-cache/native-build/noop-v1/*/generations/*.receipt` records
bind `greeting.spl` to the same SHA-256
`16cda57ea51aed5030bc9b5538557c9dc6f0205d078a9df63730494b67eba044`,
but different acquired snapshot roots, whose revision identities end in
`e56f1b6959e0f754a83137ee8404ac1d48ebbc334796447fb1d35fe5c071854a`
(prime) and
`e7158276f5656c45a5add728290a92cc3d3f84a09b096a30da9b68519679bfb6`
(edited app). Raw receipts are respectively
`a01e05c1d7f92f68407f8b7dd1d2b9ce3b01d28b41934edaee11f6cadba05fcb.receipt`
and
`9313e329b313fadb4e354343a561b2161668f3cbfdf1aaee130ef2eb6c8279b8.receipt`.
No runtime cache substitution or new timing was performed for this follow-up.

At the actual diagnostic producer `0420ce10`, the existing
`native_build_warm_receipt.spl` acquisition owner binds
`SIMPLE_SCV_REVISION_ID` and `SIMPLE_SCV_INVENTORY_DIGEST` from the verified
snapshot (alongside its root/commit/tree metadata). Its
`native_build_environment_identity.spl` module-semantic allowlist includes those
revision/inventory fields and does not exclude them from per-module projection.
Consequently a new bound revision changes the projected environment digest,
which is folded into `NativeModuleConfigFactV1.options_identity` and the native
cache scope. The current source inspected at `72771496a3ba7bf7f18f42f065e42624932f25f8`
retains this arrangement, including the separate whole-run environment key.
This is a sufficient contributor on the bound snapshot route, not proof that
it was the only changed config subcomponent: historical witness records stored
the combined hash, not complete old/new preimages. The existing bounded mismatch
classifier reports `configuration`, not specific secret config values.

The existing `build_cache_rebind_scv_snapshot_all_v1` correctly rebases physical
snapshot paths in one pass while keeping the recorded fingerprint, witness,
dependency-interface fold and object receipts. It does not grant object admission
or resolve the config mismatch. Rebinding is necessary but not sufficient.
The existing `driver_native_prelower_cache.spl` producer identity also folds the
same module environment digest. Its `native_prelower_object_key.spl` conservatively
uses all-build interface rows and full-source fallback for non-body-opaque
features (macros, generic instances, trait/default methods, inline and comptime),
and refuses unsupported instance layout. That source explicitly warns that
`SIMPLE_NATIVE_PRELOWER_CACHE=1` has not passed end-to-end native hit/miss
qualification. Do not enable it or weaken its authority to obtain a warm number.

**Proposed first implementation boundary: post-MIR object reuse only.** Keep the
full acquired revision/manifest/generation/content authority and exact producer
bound to the run, workers and published final build receipt. Do not remove them
from the whole-run fingerprint, resume guard, snapshot validation, or cache
publication protocol. Instead, only after the current snapshot is independently
admitted, define a versioned per-module semantic action identity in the existing
native witness/configuration owner. Record the current acquisition authority
separately from that action identity. Never reinterpret a historical combined
hash as the new key or allow an old scope/path alone to authorize a hit.

The versioned action must bind all facts proven to affect the emitted module:

- Stable logical module identity with exact current authenticated source bytes;
  canonical path resolution and unique owner, not unchanged filename or digest
  of only a top-level application file. Physical rebind is allowed only through
  the existing current-source authority checks.
- Actual MIR identity from the current lowering owner and complete current
  dependency/resolution/layout folds, including transitive imports, reexports,
  specializations/generics, default methods, callbacks/registries, initializers,
  globally applied macro/aspect/comptime actions, and any externally copied body.
  Require safe conservative closure when a narrower interface/ownership proof
  is unavailable; unknown facts are a miss, not an empty dependency set.
- Keep the existing full frozen storage-registry identity unless a separately
  validated per-module storage/layout closure is proven equivalent. Retain
  exact compiler producer, emitter symbol scheme, target ABI/CPU, backend,
  optimization, debug/strip/XRay, runtime/provider generation, feature and
  semantic environment configuration. Only acquisition-specific fields proven
  to be redundant to the current semantic closure may differ; no blanket
  environment allowlist exclusion. Required global initializers/aspects or
  opaque effectful providers remain conservative.
- Verify each stored object/required sidecar length/digest, complete terminal
  output state and current final link/provider/export requirements. No stale
  partial checkpoint, source generation transport or mixed-emitter witness can
  become a hit. Publication remains atomic through the existing owner.

Before implementing a split, trace each proposed acquisition-only field's actual
consumers and produce a proof that changing it cannot alter codegen while the
above facts remain equal. Keep unknown or missing config framing fail-closed.
Use bounded fixed mismatch categories or authenticated digest comparisons in
private receipts, without logging environment contents. An early HIR/MIR skip
is a separate later optimization: it requires a proven current prelower semantic
key and full proof that skipped actions are body/initializer/layout opaque.
Post-MIR reuse alone cannot meet the sub-500 ms target by assertion.

**Modern SSpec / actual acceptance matrix (not yet implemented or passed):**

| Case | Expected cache decision and correctness proof |
|---|---|
| Prime and identical unchanged build | Admitted current source authority; exact complete library/app action keys, object/sidecar digests and actual hit receipts; equivalent final output. |
| Same project, edit only app literal, immutable greeting | New acquired revision and run identity; exactly one fresh app object miss and real unchanged library object hit under the proven action key, with app output changed and greeting unchanged. Distinct fresh artifact path; no preexisting-output shortcut. |
| Change library source or transitive dependency body/interface | Miss the library and every affected consumer; if body opacity is not proven, take conservative miss. Verify final behavior, not just key inequality. |
| Change reexport resolution, default method, generic instance, macro/aspect/comptime or global initializer/layout effect | Recompute complete current action facts and miss affected objects; missing proof or opaque/global changes fail closed. |
| Change compiler/emitter, target/ABI/CPU, runtime provider/options or semantic environment | Distinct native action or admission refusal; no old object hit despite unchanged source text. |
| Changed acquisition generation only, exact same semantic closure | Whole-run authority/resume comparison remains distinct; a hit is allowed only after current source acquisition and complete separately versioned per-module action equality plus artifact verification. |
| Missing, truncated, forged or old-schema witness/object/sidecar; ambiguous logical path; source drift during acquisition | Refuse reuse and rebuild or report typed failure; do not create a synthetic complete receipt. |
| No proven prelower semantic action key | Continue actual HIR/MIR and post-MIR admission; do not count a late object hit as an early skip. |

For each case retain actual selected producer identity, current acquired snapshot,
versioned action input digests, phase counters, cache decision/reason and exact
artifacts/behavior. First execute through the admitted current compiler (or label
an exact native diagnostic component as such); the historical same-project
witness and source audit alone cannot validate a production cache change. An
object-only diagnostic can establish structure and reuse witnesses but not
executed output; complete warm-library build qualification additionally needs the
actual runtime/link capsule and exact program output. No cache identity has been
weakened, and this follow-up is not an implementation or speed claim.

#### 19.4.2 Exact baseline-ISA rejected Stage 2 object/cache diagnostic (2026-12-06)

The repaired baseline-ISA smoke `47595713519` retained the exact rejected Stage 2
candidate from source `3be3083f5bd92d7294f273566c670a18811637d5`, SHA-256
`d8bb13a0b0916711971208c3cea2474bbc2984f15163f8813e3e0060b227a985`.
The receipt identifies `compiler_cli_build` status 124 and last observed full
CLI MIR done 0 / total 4,252. It is explicitly diagnostic-only, not an admitted
full CLI. The new candidate independently verified `--version` and `--help`
(exit 0) and both bounded same-project object-only builds exited 0 without the
prior AVX-512 `SIGILL`. No runtime capsule was retained or substituted; no final
program execution or current product qualification is claimed.

The controller prepared an unchanged greeting library (SHA-256
`16cda57ea51aed5030bc9b5538557c9dc6f0205d078a9df63730494b67eba044`),
changed only the app literal from prime to fresh, and required a distinct
previously absent object path with exact private source/candidate identity.
The resulting ELF relocatables were each 1,784 bytes, with distinct SHA-256
`1a2c546f9d4dac5a96b29dadc57d032dae8904300d14fe0cadffbe8de2b90151`
and `43c3c2c02ae86763b8c79c3f0c163e3f5f0fd3c35df73468f804c430e2e815a6`.
Controller-observed traced direct process times were 24.968 s and 24.513 s.
The internal native compile progress spans were 1,929–21,986 ms (20.057 s)
and 2,009–22,244 ms (20.235 s), not separate end-to-end measurements; fresh
per-module HIR profile reported main 2 ms and greeting 1 ms. This local
single-observation diagnosis, with tracing enabled, is not a clean latency
qualification or evidence of the full smoke's thousands-module MIR cost.

Both attempts report frontend/HIR misses = 2 and native `reused 0 modules;
rebuilt 2`. Fresh SCV path rebind reports two entries. The actual persisted
`native-module-witness-shadow-v1.receipt` has matches 0/mismatches 2:
`greeting reason=witness-mismatch detail=configuration`, and main `detail=multiple`.
The greeting's MIR, dependency, resolution and cross-module layout witness fields
are exactly unchanged; its configuration hash changes from
`aa7604891737789696c30a004f6b750e2857720cc4c2892f69d7037a10109cc6`
to `8d4654b372bc67896a002dbd79c5eb78a9c5c12e62d4eb077ccd67bdd5636cde`.
The greeting cache output path is identical and its object SHA-256 remains
`c54edd0d276af1a05bec0018efc50d74966546c393edea90ef59d72d4e975e08`,
but the actual rebuild counter proves that byte equality is **not** a hit.
The provider identity receipt is unchanged. Both attempts use the same actual
cache scope `sf22b5dfb0074f1cb64652018ca2055b7`.

The identical scope constrains the investigation. At the exact candidate
source, `driver_native_build_cache_scope_for_compiler_id` explicitly excludes
closure-specific storage identity (already in the per-module configuration),
but folds actual compiler/symbol/environment/profile/target/CPU/backend/opt and
provider identity into the directory key. Same scope and same flags are not
complete config-preimage proof; the frozen storage-registry digest is now a
separate subterm to inspect. Do not attribute this exact object-only mismatch
to SCV revision fields alone, nor infer that the storage registry is necessarily
the only changed term. The historical source-level contributor in §19.4.1 is
conditional on the environment binding route and does not establish the actual
subterm on this lane. Preserve all current identity terms until actual hashed
subterm diagnostics and complete emitted-input proof identify a safe change.
The next trace is diagnostic-only and emits bounded digest terms under existing
explicit tracing, never raw configuration/environment values or new cache
admission. Same-path equal object bytes do not authorize dropping a global
storage ID or a semantic environment fact.

Raw evidence: `C:/dev/wt-perf/baseline-stage2-object-cache-result-47595713519/`
contains exact receipt, controller/source/fixture hashes, direct `.process.json`
records, bounded traces/raw stdout/stderr, ELF objects/symbols and before/after
cache manifest/metadata copies. No repeated same-source build is needed for
these observations. The 500 ms goal remains unqualified; safe reuse requires
actual current complete action/output proof, not a relabeled rejected candidate.

#### 19.4.3 Matching rejected capsule and exact configuration-subterm diagnosis (2026-12-06)

Linux smoke `47627857821`, source `676eb35feeaf2c7c35576942681accd2d67ea7b5`,
retained rejected Stage 2 candidate SHA-256
`ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd`.
The full CLI task timed out (124); this is diagnostic only. Its matched runtime
receipt has capsule identity
`8c2e5fbc8e2934b67184d91c0d8390f3101b9dd9af6a1dda240259de4ef03e14`,
source snapshot, seed, run and attempt all equal to the candidate receipt.
Candidate version/help and the same independently hashed prime/fresh object-only
fixture both exited zero. Traced direct controller durations were 9.7052302 s
and 8.6022752 s, not clean build qualification. Both independently emitted
1,784-byte relocatable ELF outputs; no runtime link was attempted in this lane.
The unchanged greeting object had identical SHA in the same cache scope
`s5a6c798f955f94b05bc12399b84672ce`, but both modules rebuilt (0 reused).
The fresh receipt still says `greeting reason=witness-mismatch detail=configuration`.

The newly shipped trace emitted exactly one canonical nine-field record in each
process. The **only changed subterms were environment and its composite
options**; compiler, target, provider, emitter, codegen, storage and profile
were identical. The actual environment digests were
`7150400e4f424d8934221c1f1aa0d4b324caf25716ced1f1f49f1e248ee1d1f6` →
`a0e1642f7cb03b4f6377caa66bea1c549be02633d306d0dd8b808f6c0262cc0a`.
This excludes storage as the observed changed subterm on this route. The
retained snapshot paths changed from revision `e56f1b6959e0f754a83137ee8404ac1d48ebbc334796447fb1d35fe5c071854a`
to `e7158276f5656c45a5add728290a92cc3d3f84a09b096a30da9b68519679bfb6`;
source-inventory CURRENT bytes also have distinct retained digests.
The existing `native_build_warm_receipt.spl` acquisition owner writes the validated
snapshot root, revision, tree and inventory fields into the environment; all four
remain in `native_build_environment_identity.spl`'s module allowlist. This supplies
source-level contributing terms, not a reconstruction of the entire private
process environment. No per-field actual snapshot capture was retained; do not
claim these are the only changed environment keys or drop them from existing keys.

The normal executable diagnostic with the verified standalone `core-c-bootstrap`
archive pair (`libsimple_compiler_backfill.a`, `libsimple_native_all.a`) also
attempted an actual prime build. The child returned 1 after 11.0140264 s,
not a timeout; it emitted both module objects and entered LLVM linking but
`compile_runtime_objects` required `src/runtime/runtime.c` despite the explicit
archive directory. Thus no native executable, fresh-app link time or output
exists for this archive-only route. The hosted Rust rlib is a retained leaf,
not a replacement for the canonical pair or synthesized managed admission.

A separate materially changed executable control used the exact supplemental
C runtime source archive at the same source commit (canonical `git archive`
SHA-256 `c3d71682224dab931502639cf5c974fb879299c752cc53099602765aa952d480`)
and the same verified retained archive pair. It performed the same-project
prime/edit sequence with a private generated C runtime cache, Linux-local PATH,
and traced direct build. Both native ELF artifacts were 57,048 bytes and the
complete output oracles (`prime\noriginal\n`, `fresh\noriginal\n`) passed.
Prime was 59.807821306 s including runtime construction; fresh was 6.047106883 s.
The fresh log explicitly says `warm cache hit (53 entries)`; all 55 observed
C cache records (objects and metadata) retained identical size, SHA, inode and
mtime. Both retained archives were opened during each build; archive opens do
not prove their members entered the final executable (the separate M20 final
link capture shows generated C inputs instead). The Simple user module cache
still rebuilt both modules, zero reused; this is a warm **generated runtime**
result, not a warm user-library or <=500 ms pass. Keep archive-only refusal
and this C-source supplement distinct.

Serialized references explicitly linked prebuilt unchanged libraries and
executed the same output oracles. C (`cc -O2`) prime 122.871484 ms / fresh
124.782183 ms; Rust (`rustc -C opt-level=2`, `rlib`) prime 172.910477 ms /
fresh 123.135784 ms. Go was unavailable on the Linux-local PATH and checked
installation paths; the earlier historical Go result is a different row.
These are individual direct controller observations, not a sample-qualified
comparison; Simple's diagnostic tracing and unmatched user-module reuse
preclude a clean product speed ratio.

**Authority separation acceptance.** The existing environment projection is also
used by the prelower cache. The post-MIR witness producer validates current
source identity against disk, emitted MIR, direct dependency/resolution/layout
facts, compiler/target/provider/emitter/options, and the current capsule and
artifact hash. Its config also feeds phase2 compatibility import, unit-producer
receipts and staged/grouped publication. A future opt-in, versioned release/no-debug
post-MIR semantic witness must not alter those acquisition/transport identities
or v1/prelower admission. Require a canonical authenticated current snapshot
owner bound to every source/fact and evidence that no emission dependency is
omitted (including source locations, macro/aspect output, ABI, initializer and
layout). Reconstruct the current complete semantic capsule before reuse; reject
incomplete proof, old-frame rows, changed dependencies/semantic environment or
artifact mismatch. Keep debug/nonqualified modes on the exact existing key. The
new SSpec guard in `cache_identity_unrelated_env_invariance_spec.spl` asserts
independently changed acquisition fields invalidate both existing v1 identities.
The proof-only implementation retains the authenticated preclosed request's
selection receipt digest, source inventory digest/generation, binding digest,
snapshot root, and exact ordered loaded source owner digest/count in
`CompileContext` only under `SIMPLE_NATIVE_POST_MIR_SOURCE_PROOF=1`. The existing
selection wire owner checks canonical receipt bytes; the phase-1 caller
compares complete loaded path/content/size membership and rejects duplicate or
foreign rows before retaining an independent compact scalar-text vector with a corruption seal
(the typed proof record remains local, and the seal grants no authority). Final native
output rechecks the same owner vectors after lowering/eviction before any
future semantic action could become eligible. No v1 key, cache admission or
object reuse is changed; invalid explicit proof mode refuses, default remains
unchanged. The receipt IO SSpec exercises actual publication/open and changed
receipt/source/size/outside/duplicate/reordered owner rejection. Activation of
a separate v2 final witness and integrated SSpec execution remain pending.

The exact extracted receipt/proof helper component passed 18 native controls
with the rejected `ef38c164` producer, actual selected SHA-256 library sources
and 53 verified generated C runtime objects retained by the M20 diagnostic.
Independent receipt wire SHA-256 was
`27300e88da928d1253ce44ab0cb09145f72b98dc456fc0d375ccc7cc7f40d8d9`;
build/link/run each exited zero. This checks Unicode physical-root handling,
changed/foreign/duplicate/reordered rows, forged receipt and damaged owner
frame without claiming integrated cross-phase CompileContext transfer. The
first attempt failed before assertions due to a controller-only function
extraction bug; one corrected exact dependency extraction passed. Evidence:
`C:/dev/wt-perf/post-mir-source-proof-controls-20261206-r2/`.

Raw object/trace evidence:
`C:/dev/wt-perf/baseline-stage2-object-cache-result-47627857821/`.
Matching archives/receipts:
`C:/dev/wt-perf/remaining-host-bootstrap-20261202/remote-47627857821/`.
Archive-only executable refusal:
`C:/dev/wt-perf/baseline-stage2-runtime-build-result-47627857821/`.
Exact supplemental source and serialized reference results:
`C:/dev/wt-perf/baseline-stage2-runtime-source-result-47627857821/`,
`C:/dev/wt-perf/baseline-stage2-reference-build-result-47627857821/`.

#### 19.4.4 Experimental final plain-leaf action v2 (source implementation)

`SIMPLE_NATIVE_POST_MIR_REUSE_V2=1` explicitly selects the initial **same-project
plain leaf** experiment. It requires the authenticated preclosed selection
owner and the release/no-debug Linux x64 built-in LLVM native executable route.
It does not change ordinary builds, the v1 prelower cache or whole-request
acquisition/admission. The dedicated `post-mir-v2` cache lease namespace and
`post-mir-leaf-v2` options domain do not import or upgrade v1 rows.

The existing compact source-owner proof now carries a separate sealed
projection of the canonical entry-closure binding. The final native owner checks
that projection and verifies the exact current SCV root/revision/tree/inventory
fields against a single validated live environment snapshot. The full existing
module-environment v1 digest remains available for transport; only those matched
acquisition fields are removed from the semantic projection. Optional commit,
source-inventory and generation fields must agree if present; unrecognized
aliases, compiler/provider/target/ABI/options, exact logical selectors,
policy/producer and storage identity remain bound. Missing mandatory fields or
mismatched authority refuse explicit v2 rather than relaxing the key.

The semantic options apply only to a complete emitted-MIR leaf with current
source hash agreement, no dependency/resolution/external-layout facts, no
statics/types/attribute or enum metadata/XRay, and a **present authoritative
empty initializer plan** for the same module (zero steps and emitted symbol).
Unavailable initializer evidence is not empty. Captured macro/aspect effects,
retained or live HIR advice, ambient logging/assignment weaving, coverage or
noncanonical aspect options/extensions block the leaf. Unsupported modules
continue to use the full v1 configuration in the isolated namespace; debug,
bootstrap, worker/prelower, grouped, phase2 compatibility, unsupported output and
provider routes refuse the explicit mode rather than mixing authority. No
broader dependent-module/cross-project reuse claim follows.

The exact native component compiled with rejected `ef38c164` and linked
against the 53 genuine retained C runtime objects passed 30 control groups
(build/link/run zero), with the actual generated global initializer running.
The two synthetic exact acquisition cases matched independent SHA-256 oracles:
full transport `3ec9b4b5a08cea241e20b8cc2e9e076f8968ada818ec05f64a4e09a0f13fd738`
versus `5e2f5208d808e0947040de6e8e34cfdfe9b63e916c51a3a8ad8d2ae3c1f760e2`,
semantic `b3c2b1ad28ce5cf7661e48420bdaeeb801f5340e715b4b1626eaddc71bd6dfd2`
unchanged. Changed semantic switches, missing/mismatched/duplicate acquisition,
invalid binding/owner frames, unknown options and blocked emitted features,
initializer and ambient aspect controls pass. Earlier manual component calls
omitted actual global initialization (all field lists were empty); the retained
same-object link-only correction uses the genuine generated initializer,
not fabricated globals. Final changed-source native component evidence:
`C:/dev/wt-perf/post-mir-leaf-v2-controls-20261206-r3/`. This is not a current
compiler or integrated cache-hit result.

The existing `warm_library_companion.py --post-mir-leaf-v2 --backend llvm`
and modern `cold_app_warm_library_spec.spl` explicitly request the experimental
lane from an admitted source-matched compiler. Same-project prime/app edit/
library edit must run exact output, see actual eligible greeting and accepted
hit digest, and prove exactly one unchanged prime object path/hash/inode/mtime
on the fresh edit; the changed library must miss. Keep the existing parser
warm-library lane separate. Seven structural receipt controls passed without
compiler execution. The integrated actual leaf hit and <=500 ms clean build
qualification remain **pending** the next rebuilt producer; do not infer either
from the component results or enable the mode by default.

### 19.5 Recorded portable native build reference (2026-12-05)

Historical Linux x86-64 WSL reference only, separate from the current
Simple compiler admission. The controller extracted pinned Go 1.22.2
Ubuntu packages verified against trusted index SHA-256 and sizes into
tmpfs; `go version` reported go1.22.2 linux/amd64. All competitors
built independent Hello World apps (unique source content/paths).
Go uses `go build -trimpath`, Clang 18 O2 with section GC/strip,
Rust O2 and stripped symbols. After one priming build per language,
six fresh applications per language were built in rotating order,
warm toolchain/standard-library cache; elapsed compile+link only,
exact stdout `Hello World\n`, empty stderr and successful exit
verified separately. Median build times:

| Compiler | Six fresh-app builds (warm toolchain) p50 |
|---|---:|
| Clang 18 | 311.934 ms |
| Go 1.22.2 | 535.287 ms |
| Rust | 577.600 ms |

Go's initial priming build was 5274.690 ms, excluded from these
warm medians. A 500 ms Simple target would be below this particular
Go sample median; no same-run current Simple pair, universal speed
claim or current compiler qualification is established.
Evidence: `C:/dev/wt-perf/linux-go-isolated-1205/{run.log,run.py}`.

### 19.6 Recorded isolated Linux provision/smoke outcome (2026-12-05)

The legitimate reviewed A12/A14 evidence PR #14529 was held at exact head 153248a41c3a4011cf56e594e1d207b2e2f6ce43 for a separate isolated Linux path-and-process smoke dispatch (run 47514295986, job 145656267270). This source includes the #14502 fingerprint diagnostic fix. The authoritative run is completed/failure: toolchain installation/cache steps succeeded; Provision self-hosted bin/simple failed. Log evidence (UTC): fingerprint-start 11:59:51 and seed-inputs-hash-pre 11:59:58, tool authority resolution and Rust seed build proceeded, Stage2 admitted-parent bootstrap started 12:14:31, Stage2 build reached compiler sanity at 12:45:43 and struct receiver/runtime capability check at 12:49:06. Actual native-cache owner marker passed at 12:50:09. These are evidence of progress beyond the fingerprint failure, not final admission.

The Stage2 compiler verification matrix began at 12:50:09 (strategy normal, profile slim, timeout 3600 s before worker-fit scaling, build threads2/test workers1) and failed at 15:24:29 with status1. The actual final verdict was ABORTED stage=stage2-compiler-tests exit=1 signal=none reason=stage2-compiler-tests. No named failing test row or explicit timeout was published; the wrapper printed only ephemeral summary/log/rejection paths. The GitHub run artifact count is zero, so no Stage2 identity or admitted Stage3/4 artifact can be recovered from this run. Do not infer the first failing test or manufacture a performance result from its source/compiler build landmarks. The separate smoke failure was not caused by the doc-only evidence change; its exact-head structural gates passed and PR #14529 merged at b004acf17a095b2140732a41733ee4af69e1097e. Current compiler tests and performance qualification remain open.

Authoritative CI evidence: https://github.com/ormastes/simple/actions/runs/47514295986/job/145656267270 . Retained controller view and failed job log: C:/dev/wt-perf/rc71-hot-call-jit-diagnostic-20261205/{linux-smoke-run47514295986.json,linux-smoke-failed.log}. This is recorded failure evidence, not a passing smoke row. Capture the actual per-test diagnostic and artifact receipts on a materially changed qualifying run before deciding a fix; avoid another identical ladder or seed-only benchmark.
## 20. Packaging, documentation and traceability

### 20.1 Composition and release artifacts

Keep build/bootstrap Phase 3 local-host and Phase 4 release/debug/provider production separate from end-user application packaging. A runtime-family choice, optimization level and static/shared placement are separate dimensions.

Recommended coherent package groups are the minimal launcher/runtime, substantial command providers, selected UI extensions/assets and separate symbols. Reuse existing package ownership and registry/release infrastructure. Avoid a new DLL per widget or duplicate runtime generation in every package.

Install a compatible generation atomically, resolve from trusted roots, retain rollback/offline behavior and report required versus optional bytes. No automatic package download/update is part of M00–M30 or ordinary basic launch.

Illustrative profile concepts—map to current SDN schemas:

| Dimension | Example choices |
|---|---|
| Optimization | default release, release-small, explicit PGO/LTO release, diagnostic |
| Runtime family | Current GC/NoGC, sync/async, mutable/immutable/noalloc families as supported |
| Placement | static reachable, shared on demand, resident |
| UI capability profile | none, restricted TUI, restricted GUI, full declared application |
| Target | Existing target triple plus required CPU/OS/board facts |
| Asset policy | Selected font/image repertoire and buffer strategy |

A strict profile rejects undeclared capability growth with a reason chain. It does not silently expand to full UI because a barrel import exposes extra symbols.

### 20.2 Repository document owners

Update the authoritative architecture/design/plan/spec sources when implementation is accepted:

| Owner | Update |
|---|---|
| Startup architecture and `simple_app_startup` documents | Entry/invocation tiers, timing milestones, actual binary proof |
| Runtime optional-provider size architecture/design/plan | Required deployment union, import/init gates, placement and memory semantics |
| Existing performance harness/spec/report owners | M00–M30, algorithms, direct controller, memory/cache/status schema |
| Native layout/linker documentation | Target facts, emitted sizes, actual consumer path, profile validity and complexity |
| Tiny TUI/GUI design | Canonical import profiles, stable types/IDs, first-use/render/memory fixtures |
| SimpleOS VM/VFS/loader/window guides | Capability levels, true mapping versus buffered/resident paths and service accounting |
| Freestanding/runtime-family guides | Flash/RAM/stack equations, board closure and noalloc proof |
| Phase 3/4 and release/package guides | Library composition versus compile granularity, provenance and support matrix |
| LSP/MCP/build runner | Retention reasons, unexpected provider/init diagnostics and performance evidence navigation |

Use existing spec hierarchy and configured generated-output roots. Do not introduce new top-level temporary/output directories. Historical harness output defaults should be migrated through the established path policy, preserving report identity and compatibility.

Maintain a traceable chain:

`requirement → accepted design/ADR → owner → fixture/oracle → artifact → raw observation → report/gate`.

The proposal does not overwrite accepted ADRs automatically. Repository protections continue to apply when future implementation changes bootstrap or other protected files.

## 21. Final completion criteria

This optimization program is complete for a declared target/profile only when:

1. M00, M10, M20 and M30 have independently built, correctness-checked artifacts.
2. File size, required deployment closure, startup milestones and named runtime-memory metrics are measured or explicitly unavailable.
3. No shell/build/cache-preparation work is hidden inside direct-app timing.
4. Common algorithms have equivalent semantics, correct outputs and first-task/sustained/scaling evidence.
5. JIT/SMF/native modes identify the actual executed implementation and any fallback.
6. Tiny TUI/GUI use canonical selected modules with stable behavior and measured useful readiness.
7. The emitted closure contains only required roots, initializers, providers and assets.
8. CPU/OS/board support is demonstrated at its actual evidence level.
9. Default compile performance and robustness remain within the agreed envelope.
10. Reproducible receipts, source references and rollback artifacts support every accepted claim.

The delivered outcome is a small, explainable executable and deployment set, predictable useful startup, understood runtime-memory bounds and competitive performance on the declared workloads.

## 22. Glossary

| Term | Meaning |
|---|---|
| AOT | Machine code generated before application execution |
| JIT | Machine code generated during runtime; tiering/warmup must be observed |
| SMF | Simple artifact format used by existing compilation/loading machinery |
| Stage-0 | Minimal invocation classification before substantial services |
| Demand closure | Transitively required code, data, initialization, exports, assets and capabilities |
| Section GC | Link-time removal of unreachable sections; distinct from heap garbage collection |
| ICF | Identical code/data folding, subject to address-identity and debug constraints |
| PGO | Optimization informed by recorded execution behavior |
| RSS | Resident pages counted for a process, including shared resident mappings |
| PSS | Proportional attribution of resident shared pages |
| Working set | Windows resident-memory accounting; distinguish private working set |
| Private commit | Windows committed private memory; not equivalent to resident RAM |
| Physical footprint | Platform-specific accounting, especially macOS; identify collector semantics |
| Peak versus sampled maximum | OS lifecycle high-water where supported versus maximum among collected samples |
| Fresh process | Newly launched runtime/application process |
| Warm artifact cache | File/code pages may already be cached; not a warm JIT process |
| Useful readiness | A complete semantically useful result or usable UI state |
| Tiny profile | Restricted imports/capabilities of canonical Simple UI |
| Resident binding | Explicit existing service/function-table composition, especially firmware/SimpleOS |
| XIP | Execution directly from supported mapped flash/storage |
| MDSOC | Existing ownership/capsule/dependency architecture used to enforce boundaries |

## 23. Sources and reproducibility notes

### 23.1 Pinned repository evidence

All R-links below use the inspected commit rather than the moving branch. The source audit was targeted: it did not execute artifacts, prove complete transitive UI ownership or certify every target. The earlier supplied UI/startup inventory is marked as carried forward in Section 2.3.

- [R1] — Pinned commit and merge identity.
- [R2] — Existing startup/size audit.
- [R3] — Existing startup budget harness.
- [R4] — Existing cross-language performance harness.
- [R5] — Interpreter/JIT/Bun/Python profiling harness.
- [R6] — Minimal native compile performance owner.
- [R7] — Internal ELF relocation-graph section GC.
- [R8] — Native layout solver inspected in this update.
- [R9] — Phase 3 native-host link/compile policy.
- [R10] — Recorded interpreter/JIT comparison, including diagnostic provenance.
- [R11] — Recorded compiler/interpreter/memory/storage comparison.
- [R12] — Prior startup/compile harness audit.
- [R13] — Runtime optional-provider binary-size architecture.

### 23.2 Primary external research

External documentation was checked during this update. Product capabilities and APIs can change; the benchmark receipt must record the actual installed version and supported flags. Documentation's vendor benchmark numbers are not Simple measurements and are not used as acceptance baselines.

- [E1] — Bun executable packaging, bytecode and supported target documentation.
- [E2] — Bun experimental AOT semantics and limitations.
- [E3] — Hyperfine command timing and warmup documentation.
- [E4] — Linux kernel process/mapping memory accounting.
- [E5] — Microsoft process memory counters and metric distinctions.
- [E6] — FreeBSD resource-usage units.
- [E7] — Bun macOS footprint reporting change.
- [E8] — Linux exec lifetime max-RSS accounting.
- [E9] — Bun JavaScript/native memory and benchmarking guidance.
- [E10] — ECMAScript numeric contracts.
- [E11] — Google Benchmark barriers, repetitions and interleaving.
- [E12] — Peer-reviewed VM warmup methodology research.
- [E13] — Microsoft CRT command-line parsing.
- [E14] — Apple launch dependency/initializer analysis.
- [E15] — Apple Silicon architectural/page-size guidance.
- [E16] — GNU ld elimination/dependency mechanisms.
- [E17] — Microsoft linker removal/folding and limitations.
- [E18] — LLVM ThinLTO summaries, parallelism and caching.
- [E19] — BOLT profile/layout scope and binary prerequisites.
- [E20] — LLVM optimization-remark evidence model.
- [E21] — Microsoft delayed DLL loading.
- [E22]–[E25] — Terminal/embedded UI reference designs.

[R1]: https://github.com/ormastes/simple/commit/e1d41e417710e7b370e3542695cb07029af87717
[R2]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/scripts/check/check-startup-size-performance-audit.shs
[R3]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/scripts/check/check-startup-perf-budget.shs
[R4]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/scripts/check/check-cross-language-perf.shs
[R5]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs
[R6]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/src/app/compiler_perf/minimal_native_compile_perf.spl
[R7]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/src/compiler/70.backend/linker/elf/section_gc.spl
[R8]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/src/compiler/70.backend/backend/native/layout_solver.spl
[R9]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/scripts/bootstrap/stage3-native-host-link-policy.sdn
[R10]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/doc/09_report/interp_jit_perf/pure_simple_interp_jit_vs_bun_python_2026-11-29.md
[R11]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/doc/09_report/cross_language_compiler_interpreter_perf_comparison_2026-11-29.md
[R12]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/doc/09_report/compiler/cross_language_startup_compile_harness_audit_2026-09-03.md
[R13]: https://github.com/ormastes/simple/blob/e1d41e417710e7b370e3542695cb07029af87717/doc/04_architecture/compiler/perf/runtime_optional_provider_binary_size_optimization.md

[E1]: https://bun.sh/docs/compiler/executables
[E2]: https://bun.sh/docs/compiler/aot
[E3]: https://github.com/sharkdp/hyperfine
[E4]: https://docs.kernel.org/filesystems/proc.html
[E5]: https://learn.microsoft.com/en-us/windows/win32/api/psapi/ns-psapi-process_memory_counters_ex2
[E6]: https://man.freebsd.org/cgi/man.cgi?query=getrusage&sektion=2
[E7]: https://bun.sh/blog/bun-v1.4.3
[E8]: https://raw.githubusercontent.com/torvalds/linux/master/fs/exec.c
[E9]: https://bun.sh/docs/project/benchmarking
[E10]: https://tc39.es/ecma262/2026/multipage/numbers-and-dates.html
[E11]: https://github.com/google/benchmark/blob/main/docs/user_guide.md
[E12]: https://soft-dev.org/pubs/html/barrett_bolz-tereick_killick_mount_tratt__virtual_machine_warmup_blows_hot_and_cold_v6/
[E13]: https://learn.microsoft.com/en-us/cpp/c-language/parsing-c-command-line-arguments?view=msvc-170
[E14]: https://developer.apple.com/documentation/xcode/reducing-your-app-s-launch-time
[E15]: https://developer.apple.com/documentation/Apple-Silicon/addressing-architectural-differences-in-your-macos-code
[E16]: https://sourceware.org/binutils/docs/ld/Options.html
[E17]: https://learn.microsoft.com/en-us/cpp/build/reference/opt-optimizations?view=msvc-170
[E18]: https://clang.llvm.org/docs/ThinLTO.html
[E19]: https://github.com/llvm/llvm-project/blob/main/bolt/README.md
[E20]: https://llvm.org/docs/Remarks.html
[E21]: https://learn.microsoft.com/en-us/cpp/build/reference/linker-support-for-delay-loaded-dlls?view=msvc-170
[E22]: https://github.com/termbox/termbox2
[E23]: https://github.com/ArthurSonzogni/FTXUI
[E24]: https://github.com/rxi/microui
[E25]: https://lvgl.io/docs/open/introduction/requirements
