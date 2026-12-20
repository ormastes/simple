# Simple 1.0 production readiness
## Language, runtime and developer tools

**Decision memo and implementation plan · 6 December 2026**  
**Reviewed baseline** [ormastes/simple, release/1.0.0 at 561151a99bb5](https://github.com/ormastes/simple/tree/561151a99bb5b3a47a4a23f1794bd40445458b2a)

**Recommendation.** Make the first production promise specific enough for an application team to rely on. A developer on a named host should be able to install an identified release, build and test a multi-package application, understand a failure in their editor, deploy the result without the compiler checkout, and upgrade or roll back. Qualify that path first. Simple already has implementations for most steps. The highest risks are selection of the wrong compiler or backend, observable differences between execution modes, unclear runtime failure outcomes, and incomplete evidence from the installed product.

**Readiness judgment.** The evidence reviewed supports continued release candidates. It does not establish a general-purpose 1.0 production claim across the five CI-stable triples. An independently qualified tool or target can ship on its own schedule. The first proposed reference workload is a hosted CLI processing real files. A long-running service adds concurrency, resource-lifetime and shutdown requirements. Embedded, GUI, web and hardware products get their own workload and qualification rows.

**Method.** I inspected source, tests, workflow definitions, release assets and job logs through GitHub. The code links below pin the reviewed commit. Historical observations carry their own date or SHA. I did not build Simple or independently run the native suite. A source finding identifies behavior visible in the implementation. A failed CI job identifies what happened to that revision. A verification item identifies a claim the sampled evidence cannot settle. This is a risk-ranked review, not a census of every module.

## 1. Release-critical findings

| Priority | Finding and evidence | User impact and first action |
|---|---|---|
| P0 | **The whole-test runner can be unavailable.** On `2c9b421caa60`, the Markdown, comment, unit and SSpec jobs all failed while resolving a Phase 4 full CLI. The SSpec log reports no acceptable Phase 3+ producer. At the audited head the resolver still searches runner-local paths and a release list using a Linux asset-name pattern. [Run and all four jobs][whole-fail] · [Resolver][whole] | A team cannot tell which language tests passed when none started. Build or resolve one attested Phase 4 test CLI per host and candidate, distribute its digest to all four jobs, then record discovery and executed counts. Preserve the phase floor. |
| P0 | **Release roles have different guarantees.** The channel policy selects one required target per candidate job. Its RC1 target is Windows MSVC and its stable target is Linux x86-64. Platform-wide CI separately declares five stable triples. Published RC.75 explicitly identifies itself as Windows Stage 3 bootstrap-only, records a successful native hello, and has no Phase 4 CLI digest. [Channel policy][support] · [CI tiers][tiers] · [RC.75 release][rc75] | Consumers need an unambiguous choice between bootstrap, developer SDK and independently versioned tools. Publish the role, supported commands, source revision and tested target alongside every asset. Aggregate target receipts for the advertised SDK. |
| P0 | **Windows backend selection needs a candidate-level test.** At `3218affcdc08` the strict bootstrap reached Stage 2 sanity. The frontend smoke selected Cranelift, which the capability policy rejected on that host/target. The job also failed to upload its failure log directory. [Windows job][win-fail] | Resolve defaults from the admitted backend before starting SCV or the frontend smoke. Preserve an error for an explicitly requested unavailable backend. Always export the actual staged log path. Rerun MSVC and MinGW independently. |
| P0 verification | **Historically, ordinary source could change meaning across engines.** The value-semantics guide records interpreter copy versus JIT alias for struct assignment, and AOT aliases on extraction from a list or dictionary. Its AOT evidence came from an August working tree. The language now specifies dictionary insertion order, including overwrite, removal and reinsert. [Value probes][values] · [Dict contract][dict] | Freeze expected observable results, then execute the same package on each claimed engine with fallback disabled. A stable engine that produces the wrong value blocks its support row. Use named probes before changing lowering. |
| P1, P0 for service use | **A typed send can report the wrong failure.** `Channel.try_send` returns a Boolean covering several rejection reasons. `Sender<T>.send` maps every rejected attempt to `Closed(value)`. The scalar provider contract describes a finite queue and rejection on full, while the legacy wrapper describes an unbounded queue. [Legacy wrapper][channel] · [Typed endpoint][typed] · [Provider contract][provider] | A worker could discard or permanently stop retrying work under temporary backpressure. Identify the active provider per product. Expose its authoritative send outcome in a new checked operation and exercise a full, still-open queue. |
| P1 | **The REPL reruns earlier statements.** The application REPL writes accumulated source to a temporary file and launches a new `simple run` for each submission. Evaluating a later expression includes previously accepted statements. [REPL evaluation][repl] | File writes and other side effects can repeat. Add an exactly-once session test. Use a persistent interpreter session for the supported interactive REPL, with explicit restart and clear behavior. Qualify the command actually shipped on each host. |
| P1 | **A robustness rule exists with a weaker default than users might expect.** With `SIMPLE_EXTREME_PUBLIC_API` unset, the publication rule warns even for robust builds. The driver separately rejects disabling ownership checks in admitted strict no-GC modules. These are distinct enforcement paths. [API policy][api-rule] · [Borrow-check driver][borrow] | Publish the effective profile and rule settings. Complete the exported-stdlib migration before changing the default. Test both fresh builds and cached SMF/native admission against the same violating fixture. |
| P1 | **The front page gives conflicting onboarding signals.** It labels the source checkout a beta, displays RC.1 and a February test snapshot, and links to a runtime matrix path that returns 404 at this commit. The matrix exists under the runtime subdirectory. The LSP help also points at a different repository name. [README][readme] · [Actual matrix][families] · [LSP entry][lsp] | Generate a short versioned install page for each supported host and role. Execute its instructions in a clean environment. Validate links and show candidate-specific test results beside the historical report. |

**One recent failure already has a source fix to verify.** At `9a39d8616bd8`, macOS runtime link-completeness failed to compile serial baud constants `B57600` and `B115200`. Linux and Windows jobs in that run passed. The reviewed source now guards the constants. Rerun the native macOS job, then check that the serial API reports or documents what happens when a requested speed is unavailable. The guarded switch can fall through to a default speed. Keep compilation, device behavior and advertised baud support as separate results. [CI run][mac-fail] · [Guarded implementation][serial]

## 2. Work that already exists

The repository's 6 December audit of 111 November initiatives is a useful index. Its baseline is `fa08a6360c9`. Three direct checks change which tasks are worth assigning now. [Earlier audit][nov]

| Earlier assessment or possible assumption | Evidence at the reviewed head | Work to schedule |
|---|---|---|
| Five MIR type-lowering expansion specs were placeholders | The table, property, stress, regression and negative files contain assertions. The table checks 31 kinds. One wide-struct case constructs 2,000 fields. [Table][mir-table] · [Stress][mir-stress] · [Test directory][mir-dir] | Execute all five through the release runner, inspect the actual boundary coverage, and reconcile the earlier 10,000-field requirement with the test scale. |
| Per-directory TLDR scheduling and traversal-plugin tests needed initial implementation | A scheduling policy, scheduler scenarios, and a traversal-plugin spec already exist. The traversal case checks which join point receives which action. [Scheduler][scheduler] · [Scheduling test][sched-test] · [Traversal test][traversal] | Run an application build, change an exported macro or aspect and compare the incremental executable to a clean build. Measure elapsed time and reused objects. |
| Typed channels or frozen package installs needed to be created | Typed endpoints already exist. The package install adapter supports frozen locks. The registry has an offline provider and authenticated frozen-graph replay, including snapshot expiry checks. [Typed endpoint][typed] · [Install adapter][install] · [Offline provider][offline] · [Graph replay][replay] | Fix loss of send-failure information and run the package flow from a released SDK on a disconnected host with a valid snapshot. Verify its behavior after expiry and on interrupted activation. |

Other foundations worth preserving include the structured CLI command registry, the five public runtime families, the edition-aware diagnostic policy, an API snapshot/diff guard, the release product inventory, and separate platform-wide compiler and tools workflows. The existing API guard describes a curated baseline of 303 symbols in 11 module files. Discover the overlap with other inventories before expanding it to cover the supported 1.x surface. [Command table][commands] · [Runtime families][families] · [Diagnostic policy][diag] · [API guard][api-guard] · [Product inventory][inventory] · [Compiler RC][compiler-rc] · [Tools RC][tools-rc]

## 3. Design for a supportable 1.x release

### 3.1 Give each product a verifiable support contract

Keep `release/version.sdn` authoritative for source and protocol versions. Keep `release/support.sdn` responsible for channel obligations. Use `config/ci_platform_tiers.sdn` for runner coverage. Extend the release product inventory to join those records with the actual asset and execution evidence. The one-target candidate rule can remain useful for one job. The publication decision must evaluate the union of all required product/target jobs. Explain the distinction between source SemVer, numbered bootstrap prerelease, SDK version and tools version in the release index. [Version authority][version] · [Product inventory][inventory] · [Candidate workflow][candidate]

| Product row | What the user can rely on | Evidence before promotion |
|---|---|---|
| Bootstrap compiler | Builds the documented next stage on a named host with listed prerequisites | Producer digest, stage, bootstrap protocol, successful next-stage build and sanity test |
| Hosted compiler and standard library | Compiles, links and runs applications for the declared backend, triple, ABI and runtime family | Installed SDK digest, implementation of advertised commands, consumer conformance and runtime dependency manifest |
| Developer tools bundle | Agreed CLI, build/test runner, formatter, LSP and debugger features for the matched SDK | Independent tools tag, exact compiler digest or tested compatibility range, packaged client/server sessions |
| Optional products | JIT, additional backends, embedded/RTOS, web, GUI, XRay/Spy and hardware tools can make narrower claims | Separate feature, backend, target and execution scope. Cross-build, emulator and physical hardware results have distinct labels. |

**Receipt design.** Add the following fields to an existing versioned receipt or reference them by digest: source commit, product role, producer phase and digest, artifact digest, tools/compiler compatibility, host and target triple, ABI, backend, runtime family, debug/release configuration, scenario manifest digest, expected/executed/passed/failed/skipped counts and log reference. Record both the bootstrap producer and the compiler under test. An earlier producer can build a current compiler. An earlier full CLI that directly runs the suite must not silently certify changes to today's compiler.

**Promotion.** Each required scenario resolves to passed, failed, blocked, or unexecuted. Store expected failures and optional scenarios separately. A missing tool, a skip, or an unexpected backend fallback leaves a required scenario unqualified. Aggregate only receipts matching the candidate and installed asset. Stage release bytes once, then promote the same digest. A re-run with different bytes is a new candidate. Reuse existing convergence and provenance mechanisms. This matches the distinction Rust makes between build and execution guarantees and the artifact identity described by SLSA provenance. [Rust target tiers](https://doc.rust-lang.org/rustc/platform-support.html) · [SLSA provenance](https://slsa.dev/spec/v1.2/provenance)

### 3.2 Make the language contract executable

Use SSpec for externally visible behavior and compiler unit tests for lowering details. Reuse the existing HIR/MIR, borrow checker, interpreter, backend and loader owners. The runner should read one expected result authored independently of the implementation, record which engine actually ran, and report disagreements as a small fixture. Agreement alone cannot detect a bug shared by every engine.

| Contract to freeze | First acceptance cases |
|---|---|
| Values, references and ownership | Assignment, argument and return, nested structs, list/dict extraction and explicit reference mutation. Check the original aggregate after mutation. Check drop counts on early return and errors in no-GC mode. |
| Numbers, text and collections | Overflow and narrowing by documented mode, signed division, NaN policy where observable, empty ranges, dictionary update/remove/reinsert through a resize, non-ASCII text indexing with the specified unit, invalid bytes at SFFI boundaries. |
| Types, matching and diagnostics | Builtin versus user enum named `Option`, generic substitution across modules, exhaustive matching, units on public APIs, visibility, stable diagnostic IDs and source spans. Compile positive fixtures and reject corresponding negative fixtures. |
| Modules, macros and AOP | Imports and exports, hygiene, advice order, separate compilation and incremental invalidation. Editing a private body, an exported signature or macro expansion must produce the same observable result as a clean build. |
| FFI, plugins and persistent objects | C layout/alignment, ownership across callbacks, disposal exactly once, host-specific calling conventions, previous SMF/package/plugin formats. Incompatible versions receive a diagnostic before activation. |

Start with the native backend and runtime family selected for the hosted SDK. Add interpreter, JIT, loader and other backends to each specific claim as receipts arrive. Preserve traceability from language rule to SSpec, compiler owner, relevant branch and release result. Use Lean or TLA+ for bounded properties such as channel close/drain and atomic install state where the model can be tied to a runtime assertion or test. [Value probes][values] · [Dictionary rule][dict] · [Enum lowering guide][enum] · [Runtime families][families]

### 3.3 Fix behavior at the owning layer

**Channels.** Introduce a versioned provider operation that returns a reason at the same point it accepts or rejects the value. Distinguish accepted, temporarily full, closed/disconnected and unsupported transfer as supported by the provider. Preserve the existing scalar ABI and legacy raw send. Expose a checked typed API that returns ownership of the unsent value when appropriate. Adding variants to a public enum can break exhaustive matches, so use a new result type or an explicit edition transition. Test concurrent close/send, FIFO drain, a real zero payload, and a full open queue that accepts work after a drain. [Endpoint implementation][typed] · [Provider semantics][provider]

**REPL.** Keep one interpreter context per interactive session. Parse and type-check a submission before execution, retain successful bindings, and execute that submission once. Rejecting a syntax error preserves earlier bindings. A runtime error after an external side effect cannot undo it and must never trigger an automatic retry. Use the same interpreter services as script execution. Add an acceptance case in which a file append followed by a read-only expression leaves exactly one line. [Current evaluation path][repl]

**Build and bootstrap.** Retain one public bootstrap entry as proposed in the compiler-libraries plan. Keep phase-1 host launchers and move stage logic into owned modules. Compile changed files within reusable libraries. Schedule independent reads, parses, codegen and writes concurrently with a memory budget and cancellation. First prove correctness with a multi-package example, a macro/AOP edit and a worker killed during output. A completed retry must have the clean-build result and no partial object visible. Make the CI producer handoff work before making a broad script migration a prerequisite for release. [Whole-test consumer][whole] · [Compiler RC workflow][compiler-rc]

**Developer tools.** Derive command help, completions, docs and smoke manifests from the CLI command registry and product role. Pin LSP/DAP/MCP capability negotiation to the shipped tool build. Drive LSP over stdio through initialize, open, edit, diagnostics, navigation, Unicode positions and shutdown. Exercise a real DAP breakpoint, local variable and continue in a supported debug configuration. For the local interpreter adapter, hide reverse-step and address breakpoints when unsupported. For MCP, assert child cleanup after client disconnect. Exercise formatting twice for idempotence and check that a failing build or test returns nonzero to both a shell and the tool protocol. [CLI projection][commands] · [LSP entry][lsp] · [DAP adapter][dap] · [Tools workflow][tools-rc]

**Compatibility and adoption.** Define what a supported 1.x source package, stdlib API, language edition, plugin ABI, package lock and tool protocol can expect between releases. Describe exceptions, warning periods and migration commands. Check additive, breaking and deliberately deprecated changes separately. Build and test a corpus of previous-version consumer applications against the new SDK, including a library with C callbacks. Add reference pages for guaranteed stdlib modules, allowed runtime families, error outcomes, minimum OS/tool prerequisites and patch support. The Go compatibility policy is a useful model for publishing the scope and exceptions. [Version fields][version] · [Existing API guard][api-guard] · [Go 1 compatibility](https://go.dev/doc/go1compat)

### 3.4 Qualify deployment and operations

- **Package and deploy.** Install into a fresh user prefix from release assets. Resolve a small dependency diamond, freeze it, export the offline inputs and rebuild on a disconnected runner. Exercise incompatible versions, a changed lock, expired metadata, interrupted installation and concurrent readers. A failed update leaves the previous generation launchable. Document refresh procedures for air-gapped sites. Compare the dependency graph, output behavior and, for reproducible targets, content digests. [Frozen replay][replay] · [Offline provider][offline]
- **Long-running service.** Run a small request/response service under steady load, bursts, disconnects, cancellation and graceful shutdown. Measure RSS after warm-up, live allocations, file descriptors, threads, fibers and worker exits. Require bounded queue behavior and cleanup on error paths. Publish a redacted diagnostic bundle containing build ID, runtime family and actionable stack or trace. Compare Spy-on and Spy-off on matched binaries.
- **Maintenance.** Name an owner per supported row and publish patch policy, issue intake, a private security-reporting route, minimum platform versions and end-of-support dates. Rehearse a defective patch, rollback and corrected release. Generate the dependency/license inventory and verify artifact provenance at installation. Audit any existing procedures before adding new infrastructure. [Candidate workflow][candidate] · [Version authority][version]
- **Performance.** Use cold and warm hello, one-file and exported-API edits, dictionary traversal, collection allocation and service steady-state workloads. Capture wall time, p50/p95, peak RSS, output size, allocation counts, compiler/backend and checksum. On ARM64 the December report could not produce pure-Simple native results on its host because the required codegen tools were missing. Its C-runtime harness and seed measurements have different meanings. Supply the admitted toolchain and remeasure the shipped compiler. Set regression budgets from repeatable baselines on named machines. Treat Go, C/Rust, Bun and HotSpot as workload-specific comparisons. [ARM64 report][perf] · [Build and web report][web-perf]

### 3.5 Apply the platform policy to what actually ships

| Target in the existing stable CI set | Candidate qualification to retain |
|---|---|
| Linux x86-64 GNU | Fresh install on the minimum supported distribution, full Phase 4 tests, native compile/link/run, deployed application and an offline package rebuild. Record libc and tool prerequisites. |
| Linux ARM64 GNU | Native execution on ARM64 with the admitted LLVM/toolchain binaries. Collect native application checksums and RSS for the workloads previously blocked on the benchmark host. |
| macOS ARM64 | Native runtime closure after the serial guard change, dynamic-library discovery from a relocated install, debugger and editor launch, and actual behavior for unsupported device parameters. |
| Windows x86-64 GNU | Run the MinGW-produced user application on Windows. Verify its DLL closure, paths containing spaces, Unicode filenames and debugger configuration. |
| Windows x86-64 MSVC | Run strict bootstrap with the qualified backend, compile using the documented SDK/CRT environment, test the full CLI, then launch the shipped app outside the build shell. |

Record host-tools support and cross-target output separately. FreeBSD, RISC-V and SimpleOS can retain the existing experimental classification while individual capabilities advance. For a firmware claim, use a bounded no-allocation workload, verify the link map and allocator usage, run reset/recovery tests in QEMU, and qualify the claimed peripheral on the named board. For a web/GUI claim, use a long-lived event-driven app, check script/native error and lifetime boundaries, then measure input-to-render latency and growth across repeated navigation. These profiles can advance independently of the hosted CLI. [Current platform tiers][tiers]

## 4. Delivery sequence and release gates

The sequence below is proposed. Owners are team roles. The first qualifying host is Linux x86-64 because the existing stable-channel policy requires it. Keep MSVC, MinGW, macOS ARM64 and Linux ARM64 visible throughout. Expand the stable claim only when each promised row has matching evidence.

| Order | Accountable owner | Deliverable | Exit condition |
|---|---|---|---|
| 1 · Restore trustworthy test execution | Release engineering and bootstrap | One candidate-matched Phase 4 CLI supplied to all four Linux test jobs. Replay the three cited CI failures on current code. Fix Windows failure-log collection. | Each whole-test lane starts, records a nonzero expected corpus and publishes actual outcomes. Any remaining failures have an owner, failing step and reproducible input. |
| 2 · Freeze the hosted language surface | Language, compiler and stdlib maintainers | Versioned semantic contract, recorded runtime family, previous-version application corpus and per-engine execution records | All mandatory semantic and public API scenarios pass under the declared configurations. No silent fallback, unexplained wrong-code result or skipped mandatory test. |
| 3 · Ship an installable compiler and matched tools | Release, package and tooling maintainers | Immutable compiler RC, independently tagged tools, generated install page, clean-host and offline journey | An unrelated application checkout builds, tests, debugs and runs after installation. Deployment runs without a compiler checkout. Upgrade and rollback preserve the preceding working installation. |
| 4 · Qualify service and additional platform claims | Runtime and platform maintainers | Checked channel outcomes, native platform receipts, service soak and runbook | Service sustains measured load within a published budget, reports overload correctly, and releases resources. Each claimed host/ABI passes native SDK and tools scenarios. |
| 5 · Promote and sustain 1.x | Release owner | Signed support matrix pointing to the already tested artifacts, compatibility and patch policy, release notes with known issues | Every required row links to a matching result and artifact. A previous-version project and rollback drill pass. Missing optional products remain individually labeled. |

**CI placement.** Keep fast structural and changed-scope checks on pull requests. Run relevant semantic pairs when compiler/runtime owners change. Run the full platform and consumer matrix nightly and on the immutable candidate. Reuse compiled libraries and immutable inputs across jobs. For promotion, require a run tied to the candidate digest. Show the facts in Caret by product → target → scenario → failing phase, with a link to the command and log. A runner-resolution failure should display zero suites executed. [Required gates][fast] · [Whole-test lanes][whole]

### Acceptance examples for SSpec and SPipe

These are proposed scenario descriptions. Register them through the existing requirement and feature inventory and reuse existing specs where they cover the same behavior.

| Scenario | Stimulus | Pass condition |
|---|---|---|
| Full CLI handoff | Present a valid Stage 3 bootstrap-only compiler to a whole-test consumer | Build and validate Phase 4 or report the blocked prerequisite. Record the actual test count and both producer identities. |
| Native semantic parity | Extract and mutate a struct in an array and dict. Run the exact same source through each supported execution mode. | Each result matches the specified copy/reference rule. The receipt proves the intended engine executed. |
| Incremental build correctness | Build an app, modify an exported macro used by two packages, interrupt one worker, then retry | Output matches a clean build, both affected consumers change and unaffected library artifacts remain reusable. |
| Channel overload | Fill a finite provider, send a unique payload, drain one item, retry and close | The checked API distinguishes temporary rejection from closure, retains ownership, and delivers the retried payload exactly once. |
| Clean desktop install | Install release and debug artifacts to a fresh host, open a project, edit a non-ASCII line, format, debug and exit | CLI and editor agree on the location, formatting is idempotent, breakpoint hits the expected source line, and no tool child remains. |
| Offline upgrade failure | Activate version A, stage B from a frozen snapshot, interrupt or reject B, then restart | A still starts. Recovery is deterministic. The CLI identifies the failed operation and exact dependency. |
| REPL effect isolation | Submit a statement appending one line, evaluate an unrelated expression, then submit invalid syntax | One appended line, earlier bindings intact, syntax diagnostic returned and session still usable. |
| Portable deployment | Copy the built app and its declared runtime dependencies to a clean target without the source tree | It starts, processes a known input and exits with the expected code. Missing optional plugins produce documented capability errors. |

**First milestone.** Publish a Linux x86-64 developer SDK candidate plus a separately identified tools candidate. From those exact downloads, run a two-package CLI that reads a file, uses a locked dependency, emits a checked result and deploys to a second clean host. Attach the Phase 4 suite results, semantic corpus, artifact identities and rollback result. This gives application teams a precise adoption decision while work continues on the other platforms and runtime profiles.

## Repository and CI references

All repository file references below resolve to the audited commit. Job and release links resolve to the individual historical records.

- Release engineering evidence: [whole-test failure][whole-fail], [Windows strict bootstrap][win-fail], [macOS runtime closure][mac-fail], [published bootstrap candidate][rc75].
- Language and runtime contracts: [value semantics][values], [dictionary order][dict], [runtime families][families], [channel provider][provider].
- Scope and comparison baselines: [November initiative audit][nov], [6 December ARM64 measurements][perf], [4 December build and web measurements][web-perf].

[whole]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/.github/workflows/whole-test-lanes.yml
[support]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/release/support.sdn
[tiers]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/config/ci_platform_tiers.sdn
[values]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/doc/07_guide/language/value_semantics_by_engine.md
[dict]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/doc/07_guide/language/dict_iteration_order.md
[channel]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/lib/nogc_sync_mut/concurrent/channel.spl
[typed]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/lib/nogc_sync_mut/concurrent/typed_channel.spl
[provider]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/doc/04_architecture/runtime/channel_provider_contract.md
[repl]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/app/repl/main.spl#L268-L327
[api-rule]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/compiler/00.common/api_publication_activation_v1.spl
[borrow]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/compiler/80.driver/driver_pipeline_passes.spl
[readme]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/README.md
[families]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/doc/04_architecture/runtime/runtime_family_support_matrix.md
[lsp]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/app/lsp/main.spl
[serial]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/runtime/runtime_core_io_exports.c#L678-L711
[nov]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/doc/09_report/november_2026_plan_research_audit_2026-12-06.md
[mir-table]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/test/01_unit/compiler/50.mir/mir_lowering_types_table_spec.spl
[mir-stress]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/test/01_unit/compiler/50.mir/mir_lowering_types_stress_spec.spl
[mir-dir]: https://github.com/ormastes/simple/tree/561151a99bb5b3a47a4a23f1794bd40445458b2a/test/01_unit/compiler/50.mir
[scheduler]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/app/build/scheduler/dir_job_policy_v1.spl
[sched-test]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/test/03_system/app/compiler/feature/dir_tldr_aspect_d1_scheduler_spec.spl
[traversal]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/test/03_system/app/compiler/feature/dir_tldr_aspect_f1_traversal_plugin_spec.spl
[install]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/app/install/main.spl
[offline]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/app/pkg/registry_offline.spl
[replay]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/app/pkg/registry_graph_replay.spl
[commands]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/app/cli/dispatch/table.spl
[diag]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/config/policy/diagnostic_policy.sdn
[api-guard]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/doc/08_tracking/api_surface/README.md
[inventory]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/app/release/product_inventory.spl
[compiler-rc]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/.github/workflows/platform-wide-rc.yml
[tools-rc]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/.github/workflows/platform-wide-tools-rc.yml
[version]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/release/version.sdn
[candidate]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/.github/workflows/candidate.yml
[enum]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/doc/07_guide/language/user_option_enum_match_lowering.md
[dap]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/src/app/dap/adapter/local.spl
[perf]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/doc/09_report/carbon_96_cross_language_matrix_2026-12-06.md
[web-perf]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/doc/09_report/build_and_web_script_perf_improvements_2026-12-04.md
[fast]: https://github.com/ormastes/simple/blob/561151a99bb5b3a47a4a23f1794bd40445458b2a/.github/workflows/required-gates.yml
[whole-fail]: https://github.com/ormastes/simple/actions/runs/47563044825
[mac-fail]: https://github.com/ormastes/simple/actions/runs/47582492705
[win-fail]: https://github.com/ormastes/simple/actions/runs/47566624768/job/145819828610
[rc75]: https://github.com/ormastes/simple/releases/tag/rc-1.0.0-rc.75
