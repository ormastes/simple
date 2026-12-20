# Making Simple competitive with Go on native builds

**Architecture, performance evidence and acceptance plan · 7 December 2026**  
Source audit of `ormastes/simple`, `release/1.0.0` at [aa3759c3c31a](https://github.com/ormastes/simple/tree/aa3759c3c31aedcc4993f38edb68d361e33fcd55). Each measurement below retains its own producer, platform and timing boundary.

## Decision

Make **dev select the fastest qualified Cranelift or LLVM configuration** for its target and required features. Choose it offline from paired build measurements. A developer can pin either backend. Give the Simple linker an independent performance target and two execution modes, low latency and parallel throughput. Keep the external linker as a selectable reference and as the qualified route for unsupported output features. Ship prebuilt core libraries and load or link extensions only when the program requires them.

Keep three decisions independent: **how the compiler itself is packaged**, **how the compiler calls its linker or backend**, and **which libraries the resulting application needs to run**. A statically packaged compiler can call an in-process shared linker and produce a standalone executable. A dynamically packaged compiler can produce the same executable. An application that imports a shared runtime has a different deployment contract. These distinctions change which timings answer the question.

A win over Go is plausible on a small cold application with warm dependencies. It is **not demonstrated** for the current Simple compiler or linker. The strongest evidence for prioritization is the tracked WSL Hello case. Dependency code was warm on both sides, yet 11.697 of Simple's 14.430 seconds elapsed outside its compiler worker. Even eliminating its entire 282 ms logged link would leave roughly 14.15 seconds against Go's 0.517 seconds. The linker needs its own work in parallel with source admission and the driver. [Matched Hello report][hello]

## 1. What the build and link measurements establish

### Fresh Go reference on the test host

I ran the same Go 1.27.4 toolchain version and executable hashes as the WSL Go action report on Linux x86-64, AMD EPYC 9V74, tmpfs, affinity to two logical CPUs, `GOMAXPROCS=2`, `-p=2`, cgo off and VCS stamping off. A different-message seed populated a private `GOCACHE`. Fifteen new application paths and same-length distinct messages forced real compile/link actions. Every executable produced its expected output. The isolated actions replayed the actual commands and import configurations written by a separate diagnostic build, each to a new output. The filesystem was warm.

| Operation, 15 observations each | Median | Observed range |
|---|---:|---:|
| Fresh application from source to executable, dependencies prebuilt | **249.823 ms** | 196.295–339.860 ms |
| Exact repeat, existing executable | **87.171 ms** | 75.332–120.852 ms |
| Go compiler process writing a fresh package archive | **11.034 ms** | 9.111–115.165 ms |
| Go linker process writing a fresh executable | **141.137 ms** | 106.430–316.278 ms |

Go emitted a 17,976-byte main archive and a 2,346,420-byte standalone executable. The link configuration named 59 package archives totalling 31,081,230 bytes. Declared bytes are different from bytes actually read. The median compile-only, link-only and ordinary build series were measured independently. Preserve those boundaries when attributing the remaining driver time. The Go toolchain came from the actions/go-versions Linux x64 build, artifact 13822456462, ZIP SHA-256 `382ec6282d93500043462c5a56cf4f868edc200949d314d94fcd7d6f0e02eb02`. [Historical tool hashes and replay protocol][follow]

### Historical matched application builds

| Scenario | Simple elapsed | Go elapsed | What was actually measured |
|---|---:|---:|---|
| WSL x86-64, tracked fresh Hello, warm dependencies | 14.430 s | 0.517 s | Three alternating fresh targets, one project compile and link each. Simple retained 54 runtime objects. Both outputs printed the expected line. Simple was 27.9× slower. |
| Same setup, existing application and executable | 4.384 s | 0.366 s | Exact repeat. Go invoked neither compiler nor linker. Simple restored the existing result. |
| WSL, untracked fresh Simple fixture in separate cohort | 17.841 s | 0.567 s | 31.5×; tracking was tested in a different checkout. The delta between cohorts cannot all be charged to tracking. |
| WSL, later combined candidate, fresh app / exact repeat | 4.258 s / 1.498 s | — | Thirty paired Simple control/candidate observations. Control 4.763 s / 1.659 s. Candidate cold link phase 263 ms. Provisional seed-native producer. |
| Windows x64, Stage 4 Cycle 5, warm Hello | 328.92 ms | 124.21 ms | Same-window medians, about 2.65×. |
| Same Windows cohort, one-line Hello edit | 2,966.50 ms | 494.28 ms | About 6.00×. A separate Windows cold-project result of 4,256.92 ms has no matched warm-library Go cold-project result in that table. |

WSL used RAM-backed storage, two workers and a different-message seed. Its original Simple producer was provisional rung 1, Cranelift prod, while the Windows report used a different Stage 4 candidate. Built-in `print` establishes runtime-object reuse. An ordinary imported Simple library needs its own proof through a second app. [WSL setup and raw samples][hello] · [Combined candidate][finalist] · [Windows report][windows] · [Imported-library acceptance status][coldlib]

### Where the time goes

| Boundary | Observed Go | Observed Simple | Engineering implication |
|---|---|---|---|
| Driver, source selection and cache admission | Go keys package build actions on their actual inputs. Separate diagnostic parent time 835.512 ms includes orchestration and tracing. | WSL tracked Hello 11.697 s outside worker. Another exact repeat spent 2.25 s on admission, 0.89 s on receipt preparation and only 2.3 ms restoring the executable. | Pin the SCV view once, read its bytes directly, share validated metadata and remove per-build Git and whole-repository work. |
| Read, parse, type, HIR/MIR, aspects | No individual Go parse/type/lowering measurements in the cited Hello runs. Compiled packages expose dependency information to importers. | One Windows edit trace: load 2 ms, parse 23 ms, HIR 43 ms, MIR + AOP 58 ms, setup 42 ms. | Time each pass and count inputs. Reuse imported interfaces and body-specific IR. The combined MIR/AOP bucket gives no standalone AOP cost. |
| Source to object, including backend | Go compiler child 20.945 ms in one WSL diagnostic and 19.125 ms in another. | Same Windows trace: 168 ms through setup, **then** 277 ms for external LLVM code generation. WSL's 2.733 s worker includes linking and other work. | Replay Simple source-to-object on the same host as Go. Isolate backend init, lowering and object writing. A meaningful compiler-only ratio is still open. |
| Link ready inputs to executable | Go linker child 176.262 ms and 142.120 ms in those two individual WSL diagnostics. First executable 2,363,228 bytes. | WSL tracked Simple logged link 282 ms. Windows logged 1,234 ms includes runtime lookup, driver and new-PE scanning. Captured Simple Hello objects on Linux took mold 24.649 ms, LLD 40.241 ms, BFD 41.017 ms in a separate three-round replay. | Compare actual linker workers and also compare time until the user has a runnable binary. Record output bytes, debug info and runtime closure. |
| Publish and repeat | A fresh Go target compiles and links. An exact repeat has neither action. | Windows edit trace includes about 133 ms publication. Earlier WSL repeats still decoded inventories. | Exact hits should publish or restore a verified output without any compiler, backend or linker work. |

The raw Go child observations are diagnostics, not p50s or a breakdown of the 517 ms row. Simple's internal linker was outside the three-engine replay. A separate one-CPU replay on different settings put LLD at 33.460 ms and mold at 41.743 ms. Linux multicore rankings and tiny one-CPU rankings can differ. The ARM64 Capsule Cranelift prod/O2 warm fixture recorded **1,255 ms internal link, 157 ms LLD, 158 ms mold**. This roughly eightfold gap against LLD on that workload is worth targeting even before a Go comparison. [Go actions and common-input replay][follow] · [One-CPU replay][replay] · [ARM64 matrix][arm]

### Why Go is fast and what transfers to Simple

Go's build cache reuses package actions. Its compiler can import compiled package data without parsing transitive dependency sources. A line is a useful editing or diff coordinate. Go's build-action cache has package/action granularity. Simple can add finer function-body and query caches below that level if it can express their full dependencies. Go's linker translates symbols into integer IDs, stores hot fields in indexed arrays and bitmaps, and bounds parallel writes to output regions. Mold provides a good reference for throughput on many-core, large-input workloads. Use all three techniques where the Simple workload has corresponding work. [Go compiler][gocompile] · [Go action keys][goactions] · [Go linker storage][goloader] · [Go linker output][godata] · [mold benchmarks][mold]

The named December 7 report, **3 SCV Issues**, identifies three immediate failures. **First**, a three-line Windows Hello triggered a 46,059-row inventory decode. Prefix-index already admitted immutable shards, keep verified readers resident where possible and count bytes decoded per new process. **Second**, entire admission occurs ahead of an exact-hit check. Try the complete closure witness first, including absent lookups, symlinks and dirty inputs. On incomplete event coverage, reconcile the relevant roots with native filesystem reads so the no-Git contract holds. **Third**, qualify these fixes in a rebuilt Stage 3/4 binary. The probed Stage 2 still started an interpreted compiler child and preprocessed `runtime_glfw.c` for console Hello. That probe timed out under heavy competing load and supplies no usable Simple/Go timing ratio. Lockless inventory refresh already exists. [3 SCV Issues report][three] · [Lockless refresh][lockless]

The October SCV issues explain why a no-op or tiny compile can still take seconds. One 65-byte Hello was admitted from a 16,357-file snapshot. A second report shows why an unchecked warm bypass could accept a symlink retarget or a corrupt copy. A third measured about 448 s in one cold admission and separately instrumented inventory, source reads, copying and verification. Preserve these correctness checks by authenticating reusable immutable data and physical membership evidence. Avoid rebuilding their proofs from every file on each command. [Hello issue][issue1] · [Warm snapshot issue][issue2] · [Cold admission issue][issue3]

## 2. Static and dynamic performance check

### Actual Simple compiler packaging

A Linux ARM64 experiment built the same 860-unit Stage 4 compiler closure using Cranelift. One executable used a shared runtime with compiler backfill. The other linked the hosted bootstrap `libsimple_native_all.a` archive. Thirty alternating pairs timed `--version`.

| Measurement | Static runtime | Shared runtime |
|---|---:|---:|
| Compiler startup p50 | 2.318 ms | 2.077 ms |
| Compiler startup p95 | 3.262 ms | 2.860 ms |
| Maximum RSS across startup samples | 7,820 KiB | 6,808 KiB |
| Total deployment, stripped | 19,671,600 bytes | 19,388,536 bytes |
| Total deployment, unstripped | 29,809,584 bytes | 33,140,096 bytes |

The shared-runtime compiler started faster in this diagnostic. It also had the smaller stripped deployment. The report has no paired compiler-build, cold application-build or isolated linker elapsed time for these two binaries. In another Linux compiler layout the four loaded tool DSOs totalled about 38 MB and hashing them warm once per process took about 20 ms. Include that identity work in direct CLI measurements and amortize it in a resident runner only when the mapped generation is pinned. [Stage 4 comparison][dynstage] · [Raw startup pairs][dynraw] · [Loaded compiler-library identity fix][dynid]

### Fresh replay using actual Simple-generated objects

I retrieved the Linux x86-64 rung-1 compiler for the original WSL report, verified its binary SHA-256 and invoked its ordinary `native-build` on a clean export with Git blocked. An executable build and the `--emit-object`, `--emit-archive` and `--emit-shared` variants each returned `SCV-E-ADMISSION: source-inventory-root-not-git` before producing output. The Git sentinel recorded zero process calls. This is a measured limitation of that producer. The pinned branch's ordinary source authority still checks Git state. There is no new whole-pipeline static/shared timing from that entry point. [Producer and original flags][hello] · [Source authority][scvfront]

To measure actual Simple inputs, I extracted three ELF objects from the compiler diagnostics of [the same CI run][ciobjs]. They implement modular addition, CRC finalization and a compiler profitability predicate. The test built an archive and DSO from the same objects and linked a precompiled C consumer that exercised all three exports over 59 variable inputs. Each executable printed `PASS 177`. Both kept the system C library dynamic; only the shared variant declared `libactual.so` as a required library.

| Operation, 31 alternating pairs after 3 warm-ups | Static p50 / p95 | Shared p50 / p95 |
|---|---:|---:|
| Produce library from the same Simple objects | **3.426 / 6.364 ms** | **15.430 / 22.484 ms** |
| Link consumer against the prebuilt library | **24.186 / 37.074 ms** | **22.324 / 29.128 ms** |
| Produce library + link one consumer, per-run sum | **28.101 / 39.655 ms** | **37.941 / 56.406 ms** |
| Launch, execute 177 checks and exit | 1.378 / 3.035 ms | 1.295 / 1.845 ms |

Linux x86-64, EPYC 9V74, one pinned logical CPU, warm filesystem, GCC 14.2.0 driver, GNU `ar`/`ld.bfd` 2.44. The paired median shared-minus-static difference was **+11.797 ms** for packaging (95% bootstrap interval +10.799 to +12.928) and **−1.892 ms** for consumer linking (−4.140 to −0.965). The run-time interval crossed zero. A rough break-even is **around seven consumer links per library rebuild** on this three-object fixture, calculated by dividing the packaging penalty by the consumer saving. It is a benchmark-specific crossover estimate. A single consumer of an already distributed library pays only the consumer cost. Static executable 16,168 bytes; shared executable 16,104 bytes plus a required 15,152-byte DSO. These are GNU tools consuming Simple objects. They establish real archive/shared-library tradeoffs while the internal Simple linker remains a distinct measurement.

### Independent host control with warm libraries

On Linux x86-64, GCC 14.2.0 and GNU binutils 2.44 produced a static archive and a shared object from the **same 24 PIC objects**, eight functions per object. Both consumers used the system C library dynamically. The test pinned one logical CPU, kept the filesystem cache warm, alternated order, deleted the previous output and verified the result and the executable's dependency table. This isolates library packaging and consumer linking with these host tools.

| Measured operation | Static p50 / p95 | Shared p50 / p95 | Pairs |
|---|---:|---:|---:|
| Produce library from precompiled objects | 6.01 / 10.61 ms | 17.34 / 28.66 ms | 40 |
| Link precompiled app using one member | 25.10 / 35.68 ms | 23.29 / 38.66 ms | 40 |
| Link precompiled app using all 24 members | 24.89 / 36.90 ms | 23.88 / 38.51 ms | 40 |
| Fresh app compilation + link, one member, prebuilt library | 56.57 / 80.32 ms | 56.32 / 80.83 ms | 40 |
| Launch consumer and check exit | 0.932 / 1.756 ms | 0.947 / 1.576 ms | 200 |

The paired median shared-minus-static difference was +11.12 ms for library production (95% bootstrap interval +9.27 to +12.85 ms) and +0.03 ms for fresh app compilation plus link (−3.11 to +2.22 ms). Per-arm medians and the median of round-level differences are different statistics. A fresh process took 47.24 µs median, 119.90 µs p95 for explicit `dlopen(RTLD_NOW)`, symbol lookup and the first call to this small library. The one-member executables were 16,216 and 15,992 bytes respectively. The latter also required a 33,624-byte DSO. Loading an actual LLVM plugin includes its own initialization and mappings.

For reproduction, generate functions `f<i>_<j>(x) = x + 1 + i + j` for i=0..23 and j=0..7, one file per i. Compile with `gcc -O1 -fPIC -c`, then compare `ar rcsD libfixture.a <objects>` against `gcc -shared -Wl,-soname,libfixture.so -o libfixture.so <objects>`. Compile one common consumer with `gcc -O1 -c`; link by exact archive or shared object with a relative runtime search path. The one-member result is 1 and the all-member result is 300. Discard three build warm-ups; time with a monotonic clock. This C-ABI fixture measures the host archiver and BFD driver. It provides no timing for Simple's parser, HIR/MIR, backend or internal linker.


## 3. Configuration and selection

Extend the existing build-mode resolver and archive configuration. The following fields are **proposed semantics** for project/target profiles; the names in this table are design names. Bootstrap and release-script flags listed afterwards already exist on their respective commands.

| Setting | Choices | Resolution rule |
|---|---|---|
| Dev backend | `auto`, `cranelift`, `llvm` | Auto reads a versioned, release-qualified table for producer, host, target, ABI, debug/Spy features, CPU and workload class. Explicit selection stays reproducible. |
| Host component linkage, separately for SCV, frontend, backend and linker | `static`, `shared`, `auto` | SCV and the ordinary syntax core are linked into the process. Start with static core as the small-CLI candidate. Provide the same linker API as a static library and a process-local shared provider. Permit all-static deployments. |
| Application library linkage, independently for core and each extension | `static`, `shared`, `auto` | Default candidate is a prebuilt archive for core and a declared dependency per used extension. Allow prebuilt shared core for a managed dev installation. Select startup-linked vs demand-loaded only where the language/runtime contract permits it. |
| Link engine and strategy | `simple`, `lld`, `mold`, qualified platform engine; `auto`, `latency`, `throughput` | Keep engine identity separate from parallelism. Explicit Simple exercises the internal engine and fails clearly if unsupported. Auto records its fallback. Release LTO uses the qualified native engine until Simple passes the corresponding gate. |
| Runner | direct CLI, runner inline for one dirty physical source file, runner worker processes for multiple files | Compute dirty files after dependency discovery. Zero files and a valid final hit skip compiler and linker. One file requiring recompilation uses the runner process; multiple files use isolated reusable compiler processes. A relink-only job invokes the linker without starting a compiler. |

For example, a Linux x86-64 team could use this proposed project profile once the new fields land. The compiler provider settings describe the installed host toolchain; configuring its build creates the selected variants. Selecting a variant at application-build time requires that it be installed.

```sdn
profiles:
    dev:
        backend: auto
        linker: auto
        link_strategy: auto
        required_debug: line_tables
        host_components:
            scv: static
            backend: auto
            linker: shared
        app_libraries:
            core: static
            extensions: static
            overrides:
                graphics: shared
```

To exercise the internal linker, select `linker: simple` with the required debug contract explicitly set. To compare binding overhead, keep that engine fixed and flip only `host_components.linker`. To test application linkage, keep the compiler unchanged and flip only `app_libraries.core`. Core vs extension controls inclusion; static vs shared controls the binding of each included library.

Existing dev resolution requests Cranelift standard/O2, internal linking, external line tables and balanced Spy. Generic target capabilities can resolve to LLVM, and the current internal resolver rejects requested debug sections and LTO. The Windows optimization report used an external LLVM route. An ARM64 Capsule matched dev/none/stripped/LLD diagnostic recorded **1,533.4 ms LLVM vs 1,609.8 ms Cranelift warm**. Its first LLVM build paid for the first runtime archive, so the cold entries cannot rank the backends. Cranelift's own code-generation advantage on other workloads is a reason to test it here. [Resolver][resolver] · [ARM64 matrix][arm] · [Cranelift design][cranelift]

For each dev contract, benchmark the fastest eligible optimization setting for each backend under the *same* line tables, unwind, Spy contract, value semantics and output requirements. Hold the link engine fixed to measure backend effects. Score cold-app/warm-library and saved-edit end-to-end latency with separate direct/runner results, and track app runtime so an unusably slow dev executable cannot win. Use predeclared weights when choosing a single default, or keep direct and resident classes separate. Recalibrate on toolchain or provider change, never by compiling twice on user builds. Without a qualified winner, use the last compatible known-good preset, mark it provisional, and preserve explicit overrides. If required explicit features are unavailable, diagnose the combination. Do not silently drop a requested feature to win a benchmark.

Reuse `--backend`, `--linker`, existing profile/target/environment/CLI precedence and `SIMPLE_LINKER`. Existing bootstrap `--p4-link-mode=one-binary` and `--needed-backends=auto|all|none|csv` control packaging. Release tools already have `--link-mode one-binary|dynlib|static`. On Windows that script currently translates a requested dynlib mode to one-binary static library units on MinGW and MSVC. Record **requested and effective** mode plus image imports, mapped provider IDs, fallback reason and table version. Verify ELF/Mach-O/PE dependency tables, load trace and actual exported entry calls. Keep the memory/concurrency-family meaning of the existing library-mode option. [Bootstrap guide][bootstrap] · [Release tool builder][toolsbuilder] · [Library mode resolver][libmode]

For the shared linker, adapt the existing job schema to a versioned in-process entry taking immutable input spans/handles, an output writer and cancellation. Link graph, diagnostics and output belong to a per-invocation session. Admit the mapped image and ABI once per process/generation. Pin it until the last operation releases it; use separate handles for later versions. Cross-target builds load a provider executable on the **host** that can emit the requested **target**. Apply the same lifecycle to LLVM and Cranelift. A dynamic provider adds mapping/relocation/init overhead at first use; a static one can still owe initialization. Time both. [Configured linker dispatch][dispatch] · [Compiler image identity][dynid]

## 4. Runtime, stdlib and compiler library boundaries

**Core** contains the ABI, allocator/lifetime primitives, basic scalar/text/collection operations, ordinary output and the smallest initialization needed by the fixture. Compiler core owns source admission, parser, semantic query interface, HIR/MIR, action graph and provider contract. **Extensions** carry independently selectable capabilities such as heavy math, crypto, graphics, specialized DSLs, extra backends and advanced tooling. Derive membership from the observed import/symbol/initializer closure, with documented exceptions for mandatory runtime hooks. For builds that use aspects or macros, their discovery and correctness are core obligations even when the executor is lazy-loaded.

The branch has an opt-in std archive and a root importing modules including compute and crypto. Its sidecar writer currently emits `iface_digest="unknown"`, and archive admission still has ABI/producer compatibility work open. Correct that before using its interface field for semantic reuse. Publish the same canonical interface, macro/aspect metadata, initializer graph, body summaries for generics/inline functions and target ABI alongside the static and shared variants. Attach the *distinct* object/archive/DSO digests, import library or stub, provider identity and search policy to the appropriate variant. Bind a manifest to verified immutable content at installation. Validate mutable or external replacements before reusing the admission. [Archive root][stdroot] · [Sidecar writer][sidecar] · [Archive admission][admit] · [Package TLDR header][header]

Ship core/extension packages per target, ABI, runtime family, instrumentation and compatible compiler schema. Ordinary consumers import typed metadata and demand-indexed members. Eager registrations, extension initializers and exported macro/aspect providers are dependency edges, including those with no ordinary symbol reference. A private body edit in a static library rebuilds its object and relinks affected final executables. A shared private body edit with compatible ABI can redeploy the DSO without relinking consumers if it changes no importer-visible facts. Pin the new DSO in the runnable deployment receipt and rerun the output oracle. An exported layout, initializer dependency, inline body, generic, macro definition or aspect match can trigger recompilation under either linkage model. A runner cannot reuse a process with stale mapped code for the new deployment.

## 5. Single-process compilation and native SCV snapshots

1. **One owner admits source.** A standalone compiler embeds SCV, parser, lowerer, one selected backend and one linker provider. A runner acquires the same SCV view and passes read-only handles to workers. Direct builds and one-file inline builds do not start a compiler child. Multi-file builds assign batches of related dirty files/SCCs to compiler processes. Each process uses bounded threads/fibers and the same in-process compiler APIs. Reuse pools across builds, isolate crashes and retry idempotent work against the same snapshot. Avoid a second worker pool inside workers. Recent source already has small-build routing; make the cutoff exactly one dirty source file across entry points. [Routing evidence][follow]
2. **Freeze before workers read.** Build a native SCV root from an immutable base plus changed blobs and directory entries. Use the filesystem journal as an accelerator and reconcile the relevant roots on a missing event, rename, overflow, retargeted symlink or unknown producer. Include directory membership and absent candidates. Capture each read stably and retry if its identity changes during capture. Require a coherent published generation or retry its reconciliation. Hermetic workers only access snapshot bytes and authorized immutable package artifacts. A live source mutation then belongs to the next generation. A clean source export with no VCS metadata is a required input. Native mode must work with no Git installed and zero Git process calls. The current source and managed-session owner still have gaps here. [SCV inventory frontend][scvfront] · [Git-using event owner][events] · [Runner authority limits][managed]
3. **Keep consistency separate from invalidation.** A snapshot ID binds complete input provenance. An action ID hashes only relevant source bytes, positive/negative dependencies, platform, resolved options, toolchain/provider and schema. An artifact ID names the actual output bytes. Two snapshots may legitimately reuse the same action. Reuse immutable spans, mapped blobs and verified archive handles. Materialize only when an external tool needs a path. A physical path, matching mtime or line number alone cannot prove reusable content. Report both ordinary Go working-tree timing and, separately, the two compilers reading the same externally frozen source view. [Lockless refresh][lockless] · [Go action IDs][goactions]
4. **Publish after successful build.** Workers stage outputs and per-action receipts. The coordinator verifies completeness and publishes one hidden SCV build commit referring to source snapshot, parent/build lineage, exact configuration, package/deployment manifests, output digests and semantic receipts. Make final success publication atomic with compare-and-swap or an equivalent transaction. Identical retries are idempotent. Concurrent builds of one source with different profiles retain independent results. A crash or cancelled build cannot publish success. Keep blobs pinned while building, serving reproducible LSP views or retaining a hidden commit. Bound retention, reconcile orphan staging after a crash, and keep locks out of compilation. Defer optional diff/history indexes after visibility. [Snapshot materializer][scvsnapshot] · [Build retention store][retention]

## 6. Parse once. Reuse TLDR, LSP, macro and AOP work safely

Use the **native Simple parser** for Simple compiler syntax, SCV structure and LSP projections. Put a reentrant parser service below all three. Key its immutable syntax result by source bytes, parser/grammar version, dialect and parse-affecting flags. Keep exact bytes/trivia and source coordinates as well as compact indexed AST nodes. Anchor node identity within its owner and generation; reconcile moves/duplicate names explicitly. The current flat parser has about 154 module-level pools. Move them under parser/session ownership before concurrent inline use. Tree-sitter is valuable for foreign languages, optional editor-only highlighting and differential testing. Its old-tree/edit API can accelerate those routes. A Tree-sitter changed range cannot authorize skipping semantic checks. The current SCV parser-session fallback reparses the file and deduplicates afterward. [Flat AST pools][flat] · [SCV parser session][parsesess] · [Tree-sitter editing][treesitter]

Apply edit lists to the last known source version. Re-lex across a safe indentation, delimiter and multiline-string boundary; continue until token stream and lexer state converge. Reparse the smallest provably closed declaration/block. Fall back to the full file for grammar switches, recovery ambiguity, changed layout reaching EOF or invalid edit coordinates. Compare the incrementally built structure with clean full parses in tests. Semantic reuse has its own dependency keys. Comments can change diagnostics, source maps or location-dependent macros even when object semantics remain stable.

| Consumer or change | Record on the producer side | Reuse and invalidation |
|---|---|---|
| Ordinary import / HIR / MIR | Per-package exported types, layouts, ABI, initializers and provider digests. Per-definition type/inline/generic/constant and body witnesses. | Load verified package TLDR. Recheck consumers of changed public facts. A private function edit typically reruns its own HIR/MIR/codegen and downstream link. Trace precise read sets and misses per pass. |
| Macro expansion | Imported/visible definition, search scope and absent names, input tokens, configuration, declared file/environment reads, macro dependencies and output digest with origin spans. | Reuse only with matching positive and negative witnesses. A newly introduced macro, changed transitive helper or changed expansion can invalidate untouched callers and their generated declarations. Treat untracked or nondeterministic inputs conservatively. |
| AOP matching and weaving | Active aspect/provider set, ordered advice, selector versions, candidate directory inventory, join-point facts and negative matches. Include macro-generated join points. | Use indexed candidate shards, recheck affected pairs and weave only affected bodies. Zero active aspects can skip weaving after proving the empty set. New aspects or newly matching functions must invalidate prior negative results. Unknown selectors, partial TLDR or incomplete history fall back to live evaluation. |
| LSP, SCV diff and diagnostics | Client/version-scoped overlay, saved base snapshot, parse identity, lexical/semantic diagnostics, source maps and position encoding. | Share immutable results when bytes and config match. Unsaved editor changes stay in their client overlay. Build saved bytes by default. An explicit overlay build pins that overlay separately. Cancel stale diagnostics. Populate derived references and history indexes asynchronously. |

Reuse `PackageTldrHeaderV1`, directory TLDR roots, macro reverse records, expansion single-flight, the AOP directory shards and native worker invalidation. The branch already routes macro and pointcut evidence through the worker, with conservative paths. Measure how often join-point-only directories fall into the unsupported `execution(*)` selector fallback. The LSP already isolates overlays and provides a virtual-summary adapter. Its live adapter currently accepts full-document sync and rejects range edits. Support client-negotiated incremental sync before claiming range-reparse wins. Share the summary gateway without making the compiler start an LSP server. Publish semantic summaries after complete successful analysis; partial editor syntax can still serve highlighting. [Directory TLDR][dirtldr] · [Macro reverse invalidation][macrorr] · [Expansion cache][macroexp] · [AOP shards][aop] · [Worker wiring][wiring] · [Selector fallback issue][selissue] · [LSP document sync][lspsync] · [LSP summary adapter][lspsummary] · [Go's gopls experience][gopls]

For cold HIR/MIR, load a precompiled package's public type environment by indexed ID and reuse its already checked imported signatures. Lower dirty declarations into function-local buffers; allocate temporaries per phase, and keep persistent data only for a query with multiple consumers. Record separately time/bytes for environment construction, name/type resolution, HIR lowering, macro expansion, MIR construction, AOP matching/weaving and enabled passes. Start with the largest measured per-file costs. No structural property of the HIR→MIR boundary establishes that Simple must compile slower than Go. Whole-program language features can enlarge the work for particular inputs; the empty-feature and local-edit cases should prove their bounded cost.

Build an explicit query graph across expansion, type checking, join-point discovery, weaving and MIR, respecting Simple's declared phase order. Where transformations can create new dependencies, process a bounded worklist or reject unsupported cycles with a diagnostic. Retain the producing macro/advice source map for editor jumps and stack traces. If only source locations change, re-emit any affected debug/diagnostic artifacts. A public TLDR, structural diff or empty textual diff alone cannot stand in for this graph.

## 7. Make the Simple linker competitive independently

**First build a replay boundary.** Capture the final resolved link job after the driver selects CRT, runtime, library variants, native dependencies and debug policy. Persist input and provider digests, ordered archives, search decisions, target flags and expected runtime behavior. Linux already has an opt-in LLD reproduction path. Extend that manifest to the Simple library entry and PE/COFF and Mach-O. Replay with a fresh output on every trial. Report two clocks: provider entry to completed output, and request to verified/published executable. Also collect the cold first provider call and steady resident call. Archive extraction, runtime bundling, codegen and OS file scanning need separate spans. [Existing replay capture][linkcapture] · [Configured job dispatch][dispatch]

| Step | Low-latency mode | Parallel throughput mode |
|---|---|---|
| Select inputs | Map only selected index pages and headers. Lazily extract members satisfying unresolved references and required constructors. Cache immutable archive symbol indexes and import stubs. | Prefetch independent headers/indexes. Shard lookup and member decoding. Resolve weak/strong symbols, archive order and COMDAT winners deterministically. |
| Resolve and lay out | Intern names once at the boundary. Use dense local symbol, section and relocation IDs; direct arrays for hot fields and bitmaps for reachability. Reserve once from counted records. | Merge per-worker symbol tables in deterministic order, group references by target/section and compute output offsets via prefix sums. Use the same resolution rules. |
| Apply relocations and write | Use one compact relocation loop over validated typed records and a pre-sized output mapping or buffer. Keep uncommon or custom relocations on their checked handler. Skip thread setup for tiny jobs. | Give workers disjoint output ranges and owned scratch arenas. Use barriers only at dependency boundaries. Apply ordered fixups, unwind/debug and final header checks after required data is ready. |
| Relink | Reuse a verified immutable link plan, archive indexes and unchanged metadata. Build a fresh output from safe ranges. | Recompute affected relocation dependents when layout moves. Use a full link on overflow, unknown relocation behavior, initializer order changes or incompatible debug data. |

Implement both behind **one semantic linker**. Select by observed object bytes, archive members actually needed, relocation count/types, debug bytes, memory limit and available workers. Fit per-format crossovers offline. Do not start a full pool just because the project lists many source files. Publish both modes' output deterministically and test byte-for-byte within a deterministic configuration. For external-linker controls, differing build IDs or section layouts require semantic/ABI checks and separate size reports.

Reuse landed fixes. The ELF linker already precomputes TLS pair membership, supports indexed archive extraction and has fast built-in relocation paths and some parallel prep. On the 200-object, roughly 120k-relocation issue the earliest 29.622 s fell to 4.498 s on the initial set; the later regenerated set measured 3.392–3.407 s and about 717 MB. Profile remaining text keys per reference, symbol-table dictionary traffic, intermediate copies, allocation bytes per relocation and image serialization. COFF already has indexed member selection and pre-sized output work. Include PE import libs, delay loads, debug/unwind and deterministic headers; on Mach-O include stubs, rebasing/binding, dead stripping, unwind and signature policy. Extend line tables before selecting internal as the normal dev linker. [ELF issue][elfissue] · [ELF archive/index changes][elfindex] · [PE/COFF and Mach-O changes][pefix]

**Simple already supports ID-indexed storage and group allocation primitives.** The attribute schema includes direct, dense column, compact array-index and sparse storage. Use owner-local IDs for hot HIR/MIR and linker arrays. Reserve owner/generation-checked handles for lifetime boundaries. Aggregate allocation here means a checked, aligned slab or bump arena for many records with the same lifetime, released once per parse, function, link session or worker. It does not require an application-language rewrite. Avoid boxed records, fresh strings or heap windows per relocation. Keep pinned mmap/AST/diagnostic references out of short-lived arenas, use explicit promotion at publication, and reset after cancellation and worker recovery. Validate RSS and allocation count on repeated resident builds. [Attribute storage][attrib] · [Allocator][alloc] · [Existing MIR cost reductions][mirfix]

## 8. Benchmarks and performance gates

**Primary claim.** Beat same-host Go on a saved, cold Hello application with its libraries already built, using the ordinary compiler driver, process-cold and with matched required output features. Keep the established every-sample 500 ms milestone for its defined host/fixture; it would still lose to the fresh 249.82 ms Go median measured here. Reference targets for engineering on this host are **200 ms whole build** and **100 ms actual link** with runnable standalone output. These are proposed budgets. Passing them does not replace winning a paired test. A resident-runner or shared-runtime win receives its own label.

| Lane | Setup and timed operation | Evidence required |
|---|---|---|
| Library producer | Same library source and backend, clean producer outputs; also replay the identical PIC objects through archive vs shared writer. | Source-to-object, package/link, index/sidecar creation, artifact size and effective exports. Measure public and private edits. |
| Application cold, libraries warm | Seed using a different-output app. New app source/action and output path each trial, ordinary driver. Run both builtin Hello and app B calling a real library from app A. | One app compile and link, zero unchanged library parse/type/HIR/MIR/emit; prove actual archive member/DSO use and changed-library result. Zero exact-executable hits. |
| Compile only | Native object from fixed app + immutable imports. Use same verified frontend for both backends. For Go replay its actual compiler command with its import config. | Parse/type/HIR/MIR, backend init/emit, wall to complete valid linkable object. Distinguish provider cold process and resident. |
| Link only | Forced fresh full link from captured inputs. Same Simple objects for internal-static vs internal-shared provider, LLD and mold/platform engine. For Go, replay its own package archives for a semantically equivalent app. | Raw worker and complete request times, input counts/bytes, relocations, selected members, peak RSS, output closure, size, debug, unwind and execution. Go uses its native object format. |
| Edit, exact repeat, relink only | Change a local private body, exported type, macro or aspect separately. Also unchanged input + present/missing output. Force link-only case without any final-image cache hit. | Expected actions and absence of unintended work, output/diagnostics match clean build. Report restore latency separately from real linking. |
| Runner and editor | New direct CLI; new runner; resident runner; one dirty file; many dirty files; LSP closed, saved, unsaved and concurrent. | Process tree, snapshot/overlay IDs, child counts, plugin opens, duplicate parsing, request latencies, cancel/restore correctness and memory after 1,000 edits. |
| Scaling and packaging | 1/10/200/1,000+ objects, sparse/dense archives, core-only vs extension-heavy app, multi-package edit and compiler bootstrap. | Serial/parallel crossover, producer vs consumer rebuild, latency distribution, pool occupancy, compile as libraries vs shard duplication, total deployment bytes, first useful output, per-worker RSS and total PSS where available. |

Vary compiler host linkage, selected linker-provider linkage and application library linkage independently. Do the complete 2 × 2 × 2 static/shared sweep on one small fixture for each qualified target, then screen interactions on larger workloads. Add the backend as a fourth factor while keeping optimization/debug contracts fixed. Perform both a clean library build and many app edits against the same prebuilt library. For an update to a compatible shared library, measure deployment/restart and first real call. Eager vs lazy loading can move work outside the build timer.

For the cold Hello milestone, use a provisional **200 ms serial time budget** on this host: 25 ms for command startup plus SCV and dependency resolution, 25 ms for parse/type/HIR/MIR, 30 ms for backend initialization and object emission, 100 ms for actual link, and 20 ms for publication and remaining overhead. These are allocations of the target, not observations. The 55 ms combined compiler allowance is much looser than the 11.03 ms Go compiler reference. It permits a whole-build win while exposing a compiler-only loss. Track source-to-object parity and link-only parity as independent release claims. For LSP, compare saved/unsaved edit-to-diagnostics p95 against the current LSP and require zero extra compiler work for identical saved inputs with the editor attached.

Use a quiet physical host for each published comparison. Start with Linux x86-64 and ARM64, then PE/COFF Windows GNU and MSVC, and macOS ARM64 with its real signing policy. Report producer SHA, backend and linker versions, cache boundaries, process state, CPU affinity/storage, filesystem cache state, runtime and compiler library bindings, debug/Spy, LTO, jobs and OS load. Time stdout-verified outputs outside the build timer. Take at least 30 alternating or randomized pairs across three sessions per decision; report p50/p95, paired ratios and a session-stratified interval, plus outliers and failures. Publish faster-than-Go only for the qualified lane when the 95% upper bound for the paired Simple/Go median ratio is below 1 and p95 meets the declared tail guard. Report failures and all ineligible combinations. An exact hit, unsupported-feature fallback or a missing library must not count as a successful full build.

For the standalone Go comparison, run equal observable behavior, similar debug requirements, and disclose the language runtime/metadata footprint. Simple internal and Go internal cannot consume identical native object formats. Use identical-object Simple/LLD/mold controls for linker algorithm speed; use equivalent-program Simple/Go controls for developer-visible link time. A shared-runtime dev result can beat Go on an edit while requiring a loader and extra files. Pair its time-to-first-output and deployment size with that result. Publish the direct and resident lanes separately.

## 9. Implementation order and regression cases

| Order | Change | Exit evidence |
|---|---|---|
| 1. Measure the current binary | Extend the existing cross-language harness with cold app/real import, static/shared proof, link replay and correlated spans. Rebuild stage 3 and stage 4 so the binary includes the change. | Source and producer IDs match, effective library modes verified, disjoint wall-clock accounting leaves at most 5% unexplained on single-worker runs; parallel runs also report overlap/critical path. |
| 2. Fix source admission and runner dispatch | Native SCV with bounded index, exact-witness fast path, immutable source reads, one-dirty-file inline and larger jobs in compiler processes. | Fresh exported tree with no Git passes; missed watch/negative input controls pass; zero Git launches, zero full inventory decodes on a verified tiny warm closure and zero child compiler for one file. |
| 3. Cut the library and semantic closure | Ship verified core/extension packages with real interface digests, separate runtime core from GUI/audio. Wire shared parser, TLDR, LSP overlay and AOP/macro evidence to the normal entry point. | Two cold applications consume the same prebuilt package. Imported parse/HIR/MIR/emit counters stay zero. Adding a formerly absent macro/aspect or required initializer changes exactly the necessary results. |
| 4. Qualify backend and link modes | Measure Cranelift/LLVM and static/shared provider initialization. Finish internal dev debug handling. Profile dense records/arenas, indexed extraction, serial write and parallel crossover. | Same-input link replays and matching executables on supported formats, source-to-object controls, fastest qualified dev policy, opt-in and forced modes traceable. |
| 5. Promote per target | Run the full benchmark with admitted tools, pin the policy table and ship verified library variants. | Cold Hello, saved edit and real link ratios and tails reported separately against Go. The previous backend/linker remains explicitly selectable on supported contracts. |

SSpec coverage should include the following independent failures:

- Same size and mtime with changed bytes; file rename, case alias, symlink retarget, newly created shadowing module, journal overflow and an external writer during compilation. A new invocation must see the edit while every worker of the old invocation remains on its pinned generation.
- Two clients edit the same document differently; a stale incremental edit arrives; formatting changes indentation or an unterminated multiline literal; the incremental parser produces the same tree, diagnostics and source coordinates as a clean parse.
- New wildcard aspect matches an existing function; macro generates a new join point; imported macro dependency or directory export is removed; advice precedence changes. Incremental result and diagnostics must equal a clean build.
- Shared library body changes under stable ABI; public layout changes; initializer-only plugin; duplicate or missing symbol; unsupported explicit static/shared mode; compiler DSO changed under the same filename. Inspect actual deployment bindings and preserve cache validity.
- No-op, one-file edit, multi-file SCC, worker crash, cancellation, concurrent publication and retention collection. Verify output and successful hidden commit are consistent. A killed worker cannot publish a successful incomplete build.
- Compare internal latency/throughput link modes and qualified external engines on weak/strong symbols, TLS, reloc overflow, archive cycles, constructors, unwind/debug, stale layout, and repeated deterministic builds. Preserve expected diagnostics and executable behavior. Keep memory bounded across long resident runs.

The immediate release decision is to keep both library variants configurable, admit the faster eligible dev backend per lane and prioritize the SCV/driver boundary alongside the internal linker. Replacing a backend or packaging a DSO alone cannot close the observed multi-second end-to-end gap.

## Reproducing the fresh object replay

Use the diagnostics artifact from the linked workflow (ZIP SHA-256 `b832bfa6aca1982594d66e29a4c82a32ea1e24dfc39f0b05d462b3eb5c2d3dd0`). Under `cache/seed-phase1/scope-0cfa6a92000cd761/objects/`, select the three objects below. In an empty directory place the objects, export map and consumer source together. Compile the same consumer once at GCC O2 and supply the resulting object to both links. The exact package and consumer link forms follow.

```sh
objects="910db18343bdcfd5.o bd122a25e153c548.o d30f35caad4d2061.o"
gcc -O2 -c check.c -o check.o
ar rcsD libactual.a $objects
gcc -shared -Wl,-z,defs,--gc-sections,--version-script=exports.map,-soname,libactual.so \
    -o libactual.so $objects
gcc -Wl,--gc-sections check.o ./libactual.a -o tstatic
gcc '-Wl,--gc-sections,-rpath,$ORIGIN' check.o ./libactual.so -o tshared
./tstatic
./tshared
readelf -d tstatic
readelf -d tshared
```

**exports.map**

```text
{ global:
lib__common__crypto__word_ops__add_mod32;
lib__nogc_sync_mut__compression__gzip__crc__crc32_finalize;
compiler__mir_opt__mir_opt__target_profitability__should_rewrite;
local: *; };
```

**check.c**

```c
#include <stdint.h>
#include <stdio.h>
extern uint64_t lib__common__crypto__word_ops__add_mod32(uint64_t,uint64_t);
extern uint64_t lib__nogc_sync_mut__compression__gzip__crc__crc32_finalize(uint64_t);
extern uint64_t compiler__mir_opt__mir_opt__target_profitability__should_rewrite(int64_t);
int main(void) {
  for (int64_t i=-29;i<=29;i++) {
    uint64_t a=(uint64_t)i*0x9e3779b1ULL,b=(uint64_t)i*i;
    if (lib__common__crypto__word_ops__add_mod32(a,b)!=(uint32_t)(a+b) ||
        lib__nogc_sync_mut__compression__gzip__crc__crc32_finalize(a)!=(uint32_t)~a ||
        compiler__mir_opt__mir_opt__target_profitability__should_rewrite(i)!=(i>0))
       return 1;
  }
  puts("PASS 177");
}
```

For each round remove only the private staging library and executable, then time packaging, linking and checked execution separately. Alternate ordering and use a monotonic timer. Warm the filesystem and pin CPU affinity. The combined column sums packaging and linking within each observation before computing percentiles.

For the Go control use `go build -p=2 -buildvcs=false -o OUTPUT APP.go` with a private seeded cache. Give the seed and each fresh application distinct output strings. Capture a separate `go build -x -work` run, preserve its work tree, reproduce the exact `compile` and `link` argument vectors including `importcfg` and `importcfg.link`, redirect outputs to fresh paths, and check the result. Go's actions here do not run Git. The historical project harness also has a `--go-action-profile` mode; its tracked-checkout precondition belongs to that harness, not to Go compilation.

### Primary raw observations in milliseconds

The Simple-object and Go experiment groups below are independent. Columns in each group share a round; a row in one table does not pair with a row in the other.

```csv
round,static_package,shared_package,static_consumer_link,shared_consumer_link,static_run,shared_run
1,4.993,18.980,25.727,37.425,1.089,1.213
2,3.459,21.029,24.642,29.128,1.638,1.315
3,4.077,21.326,24.058,26.052,2.169,1.829
4,4.332,71.610,21.813,28.933,1.193,1.760
5,2.940,12.662,21.504,28.999,0.970,1.054
6,2.895,12.644,21.405,20.440,1.207,1.273
7,2.765,11.907,18.120,18.717,1.041,1.213
8,2.970,13.180,19.659,20.666,1.606,0.936
9,4.151,15.679,27.587,22.391,1.059,1.015
10,2.615,15.525,23.213,22.000,1.161,1.168
11,3.636,15.597,27.285,22.266,1.327,1.205
12,3.250,20.049,26.852,25.183,1.364,1.348
13,3.815,14.372,27.920,23.038,0.947,1.530
14,3.418,14.391,27.671,22.324,1.523,1.190
15,4.739,15.538,27.295,21.898,0.923,1.845
16,6.470,18.446,24.236,19.495,1.378,1.261
17,3.426,15.224,26.103,18.687,1.334,1.317
18,3.915,15.016,24.186,20.046,2.714,1.659
19,4.529,12.319,21.354,19.462,0.882,1.551
20,3.202,14.030,22.966,18.804,1.513,1.592
21,3.763,18.652,25.678,23.931,2.104,1.026
22,2.502,15.430,18.722,27.946,1.040,1.476
23,2.709,20.882,21.681,19.302,3.875,1.420
24,2.581,15.039,37.074,17.746,1.564,1.295
25,4.603,22.484,37.560,25.709,3.035,1.367
26,3.230,11.364,22.851,19.528,1.837,1.143
27,3.303,16.360,24.057,27.498,1.627,2.300
28,4.747,14.790,26.317,23.829,1.267,0.971
29,6.364,15.240,22.181,27.677,1.742,1.173
30,3.200,13.253,21.655,19.682,1.867,1.547
31,2.963,19.261,24.789,23.164,1.891,1.217
```

```csv
round,go_cold_app,go_exact_repeat,go_compile_replay,go_link_replay
1,274.608,79.024,11.786,163.940
2,320.937,96.349,11.019,316.278
3,339.860,75.332,10.379,137.209
4,224.373,89.163,14.041,114.541
5,234.787,80.614,10.600,157.860
6,229.746,87.813,115.165,140.956
7,279.003,87.171,11.804,116.084
8,272.953,97.498,10.223,119.094
9,207.447,120.852,13.745,160.940
10,196.295,78.643,13.257,241.500
11,278.119,99.168,11.034,144.927
12,249.823,112.287,11.454,134.266
13,244.397,76.465,9.111,106.430
14,242.583,75.755,10.395,234.261
15,273.514,83.861,10.205,141.137
```

## Source index

The repository links in the text resolve to the inspected revision. Branch measurements predate that revision and the linked reports identify their measured executables. Public technical references are the Go team's compiler, cache, linker and gopls sources, the Cranelift project, mold's published workload descriptions and Tree-sitter's incremental edit API.

[hello]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/10_metrics/perf/go_simple_build_performance.md
[finalist]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/10_metrics/perf/release_combined_native_build_finalist.md
[windows]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/01_research/local/windows_x86_64_dev_compile_speed_post_opt_2026-12-05.md
[coldlib]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/08_tracking/check/cold_application_warm_library_acceptance_20261203.md
[follow]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/10_metrics/perf/release_build_profile_followup.md
[replay]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/10_metrics/perf/release_100_compile_startup_performance.md
[arm]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/01_research/local/arm64_compiler_linker_perf_matrix_2026-12-03.md
[three]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/09_report/perf/3_scv_issues.md
[issue1]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/08_tracking/bug/windows_hello_compile_latency_2026-10-05.md
[issue2]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/08_tracking/bug/windows_scv_snapshot_warm_authority_latency_2026_10_24.md
[issue3]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/08_tracking/bug/scv_cold_source_admission_447_seconds_2026_10_25.md
[dynstage]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/09_report/compiler/target5_stage4_dynamic_vs_static_diagnostic_2026-09-29.md
[dynraw]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/09_report/compiler/target5_stage4_dynamic_vs_static_startup_samples_2026-09-29.tsv
[dynid]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/08_tracking/bug/dynlib_compiler_cache_identity_ignores_loaded_so_2026-11-29.md
[resolver]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/compiler/00.common/build_mode_resolver.spl
[bootstrap]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/07_guide/tooling/phase3_phase4_shared_build.md
[toolsbuilder]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/scripts/release/cross-compile-platform-tools.shs
[libmode]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/compiler/80.driver/driver_library_mode_resolution_v1.spl
[dispatch]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/05_design/compiler/linker/linker_configured_dispatch.md
[stdroot]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/lib/std_archive_root.spl
[sidecar]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/app/build/std_archive/sidecar_main.spl
[admit]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/app/build/std_archive/std_archive.spl
[header]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/compiler/80.driver/cache/package_tldr_metadata.spl
[scvfront]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/app/compiler_entrypoint/source_authority.spl
[events]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/app/compiler_entrypoint/inventory_events.spl
[managed]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/app/buildrunner/scv_managed_session_v1.spl
[lockless]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/05_design/compiler/scv/lockless_refresh.md
[scvsnapshot]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/lib/scv/compile_snapshot.spl
[retention]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/lib/scv/build_retention_store_v1.spl
[flat]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/compiler/10.frontend/core/flat_pool_codec.spl
[parsesess]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/lib/scv/parser_session.spl
[dirtldr]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/05_design/compiler/directory_tldr_roots_v2_2026-11-14.md
[macrorr]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/compiler/80.driver/cache/macro_rr_invalidation_v1.spl
[macroexp]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/compiler/80.driver/cache/macro_expansion_cache_v1.spl
[aop]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/compiler/80.driver/cache/aop_match_cache_driver_v1.spl
[wiring]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/compiler/80.driver/driver_build/native_file_worker_incremental_io_v1.spl
[selissue]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/08_tracking/bug/aspect_tldr_writer_fallback_selector_never_parses_2026-12-01.md
[lspsync]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/lib/nogc_sync_mut/lsp/lsp_document_sync.spl
[lspsummary]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/app/simple_lsp_mcp/virtual_summary_source.spl
[linkcapture]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/09_report/compiler/target5_native_link_reproduction_capture_2026-09-29.md
[elfissue]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/doc/08_tracking/bug/internal_elf_linker_perf_200obj_2026-11-16.md
[attrib]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/compiler/00.common/data/attribute_schema_v1.spl
[alloc]: https://github.com/ormastes/simple/blob/aa3759c3c31aedcc4993f38edb68d361e33fcd55/src/lib/nogc_async_mut/allocator.spl
[gocompile]: https://go.dev/src/cmd/compile/doc.go
[goactions]: https://go.dev/src/cmd/go/internal/work/exec.go
[goloader]: https://go.dev/src/cmd/link/internal/loader/loader.go
[godata]: https://go.dev/src/cmd/link/internal/ld/data.go
[mold]: https://github.com/rui314/mold
[treesitter]: https://tree-sitter.github.io/tree-sitter/using-parsers/3-advanced-parsing.html
[cranelift]: https://cranelift.dev/
[gopls]: https://go.dev/blog/gopls-scalability
[elfindex]: https://github.com/ormastes/simple/pull/13992
[pefix]: https://github.com/ormastes/simple/pull/13616
[mirfix]: https://github.com/ormastes/simple/pull/13556
[ciobjs]: https://github.com/ormastes/simple/actions/runs/46519460628/artifacts/15428836843
