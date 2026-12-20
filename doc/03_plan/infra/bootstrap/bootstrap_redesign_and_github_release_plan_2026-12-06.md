# Simple bootstrap redesign and GitHub release plan

**Design proposal · 6 December 2026 · release/1.0.0**  
Source baseline [64e2870df0cc](https://github.com/ormastes/simple/tree/64e2870df0cc3facd0c51a589aee5ca4c850b1cd). The earlier file-default patch was tested locally against launcher path matrices. Native throughput, library reuse and release promotion need execution evidence.

## 1. Architecture decisions

1. Give compiler libraries explicit source ownership, interfaces and independently reusable artifacts. Compile dirty files inside each library. A library containing 200 files must support rebuilding one changed file.
2. Drive all ready work from a dependency graph. File reads, parsing, semantic analysis, code generation and object writes for different files can overlap. Retain global phase barriers only under explicit phased scheduling or where language semantics require a decision across modules.
3. Keep one production bootstrap command, `scripts/bootstrap/bootstrap.shs`, plus `phase1.sh` and `phase1.bat` for creating the first executable. Put phase implementations in compiled Simple modules. Retire other bootstrap scripts after converting their callers. This scope includes bootstrap-specific Python, Perl, PowerShell and shell helpers. Independent repository tooling, CI workflow definitions and executable SSpecs have separate ownership.
4. GitHub Actions builds and qualifies the slim debug and release compiler first. A downstream matrix consumes that exact compiler to build all declared tools and libraries. Compiler and tools have independently versioned releases.

## 2. Split the compiler into buildable libraries

The existing library-unit planner, interface digests, archive publisher and link receipts provide the starting point. The current selector returns flat objects for one-binary mode. Change it so a single executable can be linked from cached static archives. Keep artifact packaging, compile scheduling and final static/dynamic linkage as independent options. [Current link selector](https://github.com/ormastes/simple/blob/64e2870df0cc3facd0c51a589aee5ca4c850b1cd/src/compiler/80.driver/driver_build/library_unit_link_v1.spl)

| Proposed unit | Owns | Dependency / link rule |
|---|---|---|
| compiler-common | IDs, diagnostics contracts, source spans, artifact and target descriptors | Leaf. Filesystem, scheduler and provider implementations stay with their owners |
| frontend | Lexer, parser, core AST, import and declaration extraction | Depends on common. Emits an immutable syntax handle and module interface input |
| semantics-hir | Resolution, types, contracts, borrow analysis and HIR | Consumes frontend interfaces. Co-locate mutually recursive components initially |
| mir | HIR-to-MIR lowering, MIR representation, verifier and required transforms | Uses typed interfaces and explicitly requested generic/inline bodies |
| backend-api | Codegen request, target capabilities, object and diagnostic contracts | Depends only on shared representations. Concrete providers implement this API |
| host-codegen and host-link | Selected native CPU provider and object/link support | Statically linked into slim CLI. Select other target providers by manifest |
| compiler-driver | Dependency planning, incremental orchestration, cache admission and linking | Depends on API contracts and compiler stages. Bind concrete providers at composition root |
| optional compiler libraries | Extra optimizers, non-host backends, packaging, debugger and diagnostic services | Separate artifacts with named consumers. Preserve required debug/spy functions in slim debug |
| slim CLI | Startup, arguments, composition and dispatch | Thin entry links the required libraries. BuildRunner, TestRunner and other tools have separate entries |

These are proposed boundaries. Generate the real import graph first. Collapse strong dependency cycles for the first migration, then break them through smaller interface modules where the measured closure justifies it. Every compiled source has one implementation owner per target/profile. Verify static registration roots, generic instantiation ownership, linker ordering, and ELF/Mach-O/COFF symbol visibility before moving a boundary.

Each library publishes a manifest containing its owners, exported ABI, dependency interface digests, required bodies, target, compiler/runtime identity, flags, member objects and archive/shared-library digest. A private edit rebuilds its affected objects and archive. Static consumers relink. A compatible shared-library update can reuse consumer code but must update and requalify the deployment manifest. Interface changes invalidate actual consumers. Include macro expansion, AOP weaving, generated inputs, inline/generic bodies and negative lookup dependencies in matching keys. Debug and release retain distinct codegen keys.

**Cutover test.** Build the CLI, BuildRunner and TestRunner in one cold graph. For every common library key, require one successful publication and three traceable consumer edges where applicable. On a second run require zero redundant compiles. Change a private function, then an exported type, and compare actual rebuilt units with the expected dependency closure. Cross-check outputs against the legacy compiler using the same sources and target.

## 3. Pipeline files through fibers, threads and processes

Use the existing common task scheduler and Carbon worker pool. One supervisor grants CPU and memory capacity to bootstrap, build and test jobs, including nested jobs. A persistent worker process owns compiler scratch memory. CPU work runs on bounded worker threads. Fibers yield while awaiting I/O, dependency publication or process completion. A blocking filesystem backend uses a bounded I/O thread pool behind the same completion interface.

| Stage | Start when | Publish / release |
|---|---|---|
| Read and cache lookup | Frozen source identity and file path available | Immutable bytes or mapped handle. On an admissible object hit, satisfy the file directly |
| Parse and extract interface | This file’s bytes arrive | Imports and declaration summaries. Enqueue newly discovered reads immediately |
| Resolve and type-check | Required interfaces are ready | Typed interface and requested bodies. Resolve a cyclic group’s declarations together |
| Lower, optimize, emit | Required type/body dependencies are complete | Object in worker-private staging. Release AST/HIR scratch as its last consumer finishes |
| Write and validate | A buffer or staged object is ready | Verify digest, atomically publish, wake dependent tasks. Transfer buffer ownership until write completion |
| Archive, link and test | This artifact’s required members or libraries are sealed | Publish the library, executable or test receipt while independent work continues |

For example, with two CPU slots, a fiber can read C while two threads parse B and lower A. As A finishes codegen, the I/O lane writes its object while its CPU slot starts C. A long B can continue lowering while the library containing A becomes ready. This requires per-file completion events throughout the driver. A parallel loop inside each global stage still incurs the stage barrier.

**Resource rules.** Bound queues by bytes as well as item count. When memory pressure rises, pause prefetch and prioritize tasks that finish an object and release memory. Park dependency waiters without consuming CPU permits. Reserve capacity for completing writes and waking dependents. Use a shared immutable source/parse/interface cache, read-only mappings of compiler images and libraries, and private attempt directories for writes. Reap a crashed process before reclaiming its leases. Retry unfinished units with a bounded attempt count. At one CPU, serial file compilation must work within the admitted memory budget. Report the limiting resource if even one file cannot fit.

**Staged option.** `--build-mode=file` is the default. `--build-mode=phased` places explicit HIR, MIR and object barriers over the same file IDs and library graph. `--from` and `--to` select bootstrap generations independently. Remove shard-count tuning and shard-generated link inputs from normal invocations after both modes pass equivalence tests. Retain cache readers or versioned migration for admitted older artifacts.

**Evidence.** Emit file ID, library ID, dependency-ready time, queue/start/finish times, worker PID/thread, bytes, cache result and reason for waiting. Test with a controlled slow read, a slow write, independent CPU work and one dependency cycle. Assert a real read/parse overlap and write/codegen overlap on different files, concurrent CPU work at jobs=2, and correct ordering on dependent files. Compare jobs=1/2/4/8 using matched cold, warm and one-file-edit workloads. Report wall time, critical path, busy CPUs, peak private and proportional memory, first-object time and artifact equivalence. Preserve the existing process-tree memory cap.

## 4. One main script and two Phase 1 launchers

| Retained file | Responsibility |
|---|---|
| scripts/bootstrap/bootstrap.shs | Sole command for bootstrap options, seed discovery and dispatch. Execute the admitted bootstrap manager after seed availability |
| scripts/bootstrap/phase1.sh | Build or locate the pinned seed and runtime on POSIX, verify identity, emit the seed receipt |
| scripts/bootstrap/phase1.bat | Same Phase 1 contract on Windows with native argument handling and exit codes |

Keep the main SHS executable under its documented POSIX shell. Windows CI runs it through Git Bash after native Phase 1. A host requiring bootstrap without Bash uses the seed-built Simple manager after phase1.bat. Both routes consume the same versioned options and receipts. Keep seed preparation independent of any library that requires the new compiler. First prove the seed can build the small manager, then use that manager for P2 onward.

**Proposed options.** Preserve `--full`, `--from=N --to=N`, `--with-p6`, `--with-p7`, `--build-mode=file|phased`, `--jobs`, backend/target/toolchain selection, debug/release selection, output and cache roots, bounded memory, resume/receipt checks, dry-run, path-check, keep-going and fail-fast. Add typed product selection for slim compiler, all libraries, all tools and their combined inventory. The main command accepts current option spellings during migration and emits the resolved configuration. Maintain the existing P1 seed, P2 admission, P3 debug, P4 release, P5 essentials and optional P6/P7 verification semantics. Explicit product selection lets CI build a slim compiler without incidentally building every tool.

**Deletion procedure.** Inventory callers in workflows, RC jobs, OS/Windows launchers, package scripts, docs, tests, Make targets and generated manifests. Give each behavior a compiled Simple owner or a Phase 1 owner. Port process supervision, source pinning, read-only cache authority, crash recovery, evidence validation and deploy transactions before deleting their shell implementations. Replay each old invocation against the new command, comparing actions, artifacts, exit status and failure propagation. Switch all consumers and the protected-script manifest in the same migration. Remove wrappers and old helper implementations once direct, sourced and generated references reach zero. Add a CI allowlist for the three production bootstrap scripts and a test that runs the main command in a distribution containing only those scripts plus declared binaries, libraries and data.

## 5. GitHub Actions build order

Extend the existing bootstrap contract and release workflows. Give one workflow ownership of publishing each tag family. Audit existing T32 tool publication before adding it to the general tools inventory. The following are proposed jobs and dependencies.

| Job | Inputs | Passing output |
|---|---|---|
| plan | Exact source SHA, package inventory, supported target/profile matrix | Versioned build plan, expected artifact IDs, release intent |
| slim-debug and slim-release | Plan plus pinned seed for each host | In parallel where resources permit, build slim compiler from library units. Upload compiler, runtime, libraries, symbols where appropriate, and build receipts |
| qualify-compiler | Both profile matrices | Debug/spy and release smoke, self-host rebuild, file/phased equivalence, closure limits, provider/ABI checks. Produce immutable compiler manifest |
| all-libraries | Qualified compiler manifest | Build all declared runtime, compiler, plugin and package libraries for supported targets. Reuse matching bootstrap library artifacts. Emit inventory and digests |
| all-tools | Qualified compiler and each tool’s library artifacts | Build and run smoke tests for every declared tool, including BuildRunner/TestRunner. A coarse CI job may await the library matrix initially. A combined downstream build graph can start each tool when its own libraries are ready |
| qualify-distribution | Tool and library artifacts and expected inventory | Verify complete inventory, install in a clean directory, run tools there, verify ABI and artifact hashes |
| publish | Approved release intent and qualifying manifests | Publish the corresponding compiler or tools release under its own tag |

Pull requests run slim debug and release on the primary host. Run downstream library/tool qualification on release-branch integration, release candidates and explicit full-matrix dispatch. Required release targets must all pass. Record unsupported targets with a declared reason. Use native Linux x86-64/arm64, macOS and Windows runners where available, plus declared BSD/SimpleOS verification lanes. Export caches separately from immutable handoff artifacts. Download the qualified same-run compiler by digest, including on retries. Reserve write permissions for publication jobs and pin third-party actions by commit.

Track the slim source closure and direct executable ownership separately from the number of objects hidden behind archives. The 5 December report records 1,443 files for the Linux slim CLI walk and 1,475 for the bootstrap compiler. First enforce the comparable existing per-profile ratchet, then qualify ≤1,200 and ≤1,000 against identical entry, target, profile and counting method. Run essential compile, interpret, load and test scenarios alongside the size gate. [Recorded baseline](https://github.com/ormastes/simple/blob/64e2870df0cc3facd0c51a589aee5ca4c850b1cd/doc/03_plan/compiler/frontend/slim_core_1000_replan_2026-12-05.md)

## 6. Independent release tags

| Product | Example proposed tag | Publication gate |
|---|---|---|
| Compiler candidate | compiler-v1.0.0-rc.1 | Slim debug/release and compiler qualification complete. Publish as prerelease so downstream tools can test these exact bytes |
| Stable compiler | compiler-v1.0.0 | A selected candidate passes the full downstream tools/libraries campaign. Promote its already qualified bytes and record candidate digest |
| Tools candidate | tools-v1.2.0-rc.1 | Complete tool/library inventory passes against a named compatible compiler candidate or stable compiler |
| Stable tools | tools-v1.2.0 | Qualified tools artifacts pass clean-install tests against the designated stable compiler digest |

A compiler RC can ship while tools qualification is running. A failed tool blocks distribution qualification and stable promotion for that campaign. A tools-only change can select an existing stable compiler, verify its signed manifest/digests and release tools independently. The tools manifest records its own source SHA, version, compiler tag and digest, runtime ABI, target triples and library dependencies. Package compiler-private libraries with the compiler and tool-owned libraries with tools. Reference shared dependencies by immutable artifact ID to avoid conflicting installations.

Use a maintainer-authorized workflow dispatch to choose product, version, SHA and promotion source. Validate the tag pattern and ancestry. Serialize publication per product/version. Create the release as a draft, validate uploaded assets against the manifest, then publish. A retry can finish an identical draft. Reject an existing tag or published version bound to different content. Run dependent jobs through explicit workflow dependencies within the promotion run so publication does not depend on a second tag-push event. Retain old tag URLs and publish the mapping in release notes.

## 7. Delivery sequence

| Change | Exit criterion |
|---|---|
| 1. Inventory and baseline | Reproduce both slim profiles, list every compiler source owner, existing bootstrap option, production script caller, supported library/tool product and release publisher |
| 2. Compiler library slice | Build common + frontend as reusable units. Demonstrate two native consumers, one publication, correct incremental invalidation and reproducible outputs |
| 3. Complete compiler partition | Move remaining units in dependency order. Static slim, shared hosted, debug and release outputs pass native self-host and ABI checks |
| 4. Async execution | File-stage overlap, bounded serial file lane, worker-crash recovery and measured parallel speedup on independent workloads pass. Explicit phased mode produces equivalent results |
| 5. Consolidate entrypoints | Three-script allowlist, standalone bootstrap distribution, Windows and POSIX argument parity, receipt replay and interruption/resume pass |
| 6. Enable CI and split releases | Dry-run both tag families on disposable versions, exercise failed tool and interrupted upload, then promote a real candidate through both qualification matrices |

This document specifies the intended migration. Runtime performance, the 1,000-file budget and release readiness require measurements from the new pipeline.
