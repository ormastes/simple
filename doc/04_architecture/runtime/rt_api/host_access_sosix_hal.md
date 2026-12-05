# Simple host access through SoSIX and HAL
## Architecture, implementation plan and acceptance criteria

**Design proposal for release/1.0.0 · 2026-12-02.** The release-branch files linked below establish the starting point. New policy fields, tags, commands and gates in this document are proposed. Current violation counts and performance require a measured branch baseline.

## 1. Decision

Keep host-access lint a first-class tool. Ship a small local check in ordinary compilation, using the import and native-binding information already encountered during resolution. Put source searches, repair suggestions and dependency explanations in lint. Put whole-program analysis, native artifact inspection, hostless builds and formal verification in the analytic build. Trusted release executables require zero policy instructions, startup reads or additional provider loads.

Use SoSIX for operating-system services and HAL for device or hardware operations. An approved provider implements a portable contract. An approved startup or emergency primitive may bypass that contract for a specific operation. Pure computation, target-independent SIMD semantics and choosing an instruction during code generation do not themselves access the build host. Distinguish the compiler reading its host's CPU features from the compiler emitting a feature test into a target executable. Record execution domain (build host, target runtime, or guest) wherever it affects a decision.

## 2. Release-branch starting point

| Existing component | Design consequence |
|---|---|
| [raw_rt_access.spl](https://github.com/ormastes/simple/blob/release/1.0.0/src/compiler/35.semantics/lint/raw_rt_access.spl) implements RAW-RT-001/002/003 as textual warnings and accepts provider path patterns. | Retain public rule IDs, interpreter-friendly fallback and existing fixtures. Add canonical binding identities for definitive diagnostics. A matching directory or suffix alone cannot authorize a new native operation. |
| [check-no-direct-rt.shs](https://github.com/ormastes/simple/blob/release/1.0.0/scripts/check/check-no-direct-rt.shs) distinguishes roots, baseline/revision and critical modes. Its comments identify pure functions counted by the prefix heuristic. | Record revision, roots, mode and exclusions with each baseline. Compare old and new findings site by site. Preserve stricter existing scopes while changing the detector. |
| [SoSIX runtime unification design](https://github.com/ormastes/simple/blob/release/1.0.0/doc/05_design/runtime/sosix_runtime_unification_design.md) identifies shared contracts, native adapters, runtime registration and platform qualification. | Extend the existing owner for an operation. Validate registration and actual provider behavior as part of a migration. A declaration alone cannot establish that a replacement works. |
| [Startup architecture](https://github.com/ormastes/simple/blob/release/1.0.0/doc/04_architecture/startup/00_startup_architecture.md) separates the pure launch plan, argv adapter, loader and SimpleOS launcher. | Tag the native primitive belonging to the adapter. Keep launch decisions pure and enforce the existing prefetch restrictions. |
| [Lean verification contract](https://github.com/ormastes/simple/blob/release/1.0.0/doc/04_architecture/infra/misc/lean_verification_contract.md) defines proof states and release qualification. | Reuse its proof inventory, cache invalidation and FormalStatus. Add host-access obligations to that workflow. |

## 3. Cost and placement

| Execution path | Required work | Cost paid by | Decision |
|---|---|---|---|
| Normal Phase 3/4 compilation, debug and release | Fetch cached module role. Check restricted imports, foreign declarations and resolved references already classified as native, including native intrinsics and raw assembly entry points. | Compiler, once per affected import or native reference | Always on for migrated scopes. An exact grant check runs only on candidates. No extra tree walk, repository scan, proof loader or emitted runtime check. |
| Local lint and LSP | Use resolved identity when available, identify aliases/re-exports, locate source tags, report unsafe public types and suggest a matching wrapper. Scan edited modules and reuse summaries. | Explicit lint run or background editor work | First-class even when ordinary compilation succeeds. An unresolved text candidate receives a provisional warning. |
| Analytic build | Compute cross-module reachability, inspect expanded and lowered operations, compare native objects and final images, check startup closures and run hostless tests. | CI or explicit developer invocation | Required for affected merge scopes. Full supported matrix before release. Publish a separate timing report for each stage. |
| Formal verification within analytic build | Replay affected Lean obligations and bounded TLA+ configurations. Reuse valid evidence keyed to the exact inputs. | Analytic CI workers | Run when policy, extraction, startup transitions or trust boundaries change. Full required suite for release qualification. |
| Optional instrumented analytic execution | Trace selected interpreter/JIT/provider calls or early initialization on test fixtures. | Instrumented test process only | Use when static evidence leaves a behavioral question. Report observed coverage. Keep instrumentation out of shipped artifacts. |

**Performance budget.** Proposed ordinary compiler target is at most 1% median regression for a representative clean build and a single-module incremental rebuild. Compare no-op rebuild and tiny programs in absolute milliseconds as well. Record runner noise before setting an enforceable absolute threshold. Separate the compiler's own startup and image size from those of the application it produces. Additional lint or proof dependencies statically linked into the normal compiler can harm CLI startup even if never executed. Keep them outside its default link closure.

## 4. Tagging intentional access

Use a reviewed, versioned SDN policy in the existing architecture configuration. Give each intentional binding a stable ID. Reference it from the smallest owning declaration using existing attribute metadata where supported. C, assembly, generated objects and bootstrap forms can use a sidecar mapping the same ID to an exact symbol, object member or instruction site. During bootstrap the build driver can supply a precompiled policy table to the resolver. This design needs no new grammar or runtime attribute reflection.

**Illustrative record** (field names proposed, YAML notation for readability):

```yaml
id: startup.linux.map_image
owner: runtime-loader
role: startup_adapter
binding: linux_entry.map_initial_image
execution_domain: target_runtime
target: x86_64-linux-gnu
phase: pre_runtime
operation: vm.map_initial_image
native_binding: libc.mmap
permitted_entry: native_image_entry
lifetime: architectural
reason: initial image mapping precedes SoSIX initialization
evidence: startup_map_before_handoff_spec
```

The example assumes a libc-backed adapter. A direct syscall or Windows mapping adapter receives its actual binding and ABI. Use a marker such as `@host_access("startup.linux.map_image")` only as a reference. The validator matches owner symbol, execution domain, target, native operation and grant. Capability bits are a fast rejection filter. The exact grant determines approval. Phase and permitted entry are checked against the reachable graph in the analytic lane. Pin artifact identity for opaque binaries. Root policy grants authority and child policies may narrow it. Copying a tag, adding a wrapper or re-exporting an implementation symbol confers no authority.

| Intended role | Grant | Prohibited expansion |
|---|---|---|
| SoSIX provider / HAL device provider | The target's implemented contract operations and their private primitives | Public exposure of raw handles or arbitrary host calls through the portable facade |
| Stage-0 / CRT / bare-metal reset | ABI entry, initial stack/argv access and required bootstrap operations on the exact target | Import of a full initialized runtime into early entry |
| Early loader / startup fast path | Exact read, map or prefetch primitive, reachable from designated entry and phase | General application access to the helper, or execution during hover prefetch |
| Allocator bootstrap / emergency crash reporting | Minimal mapping or emergency write where normal services are unavailable | General file I/O, allocation recursion or normal logging from the emergency path |
| JIT, CPU probe, SIMD, GPU and debug adapter | Specific native operation under its selected backend/profile | Whole-backend exemption or forced indirect dispatch in a hot loop |
| Compiler-generated ABI helper | Backend-originated operation with evidence and a target-specific helper mapping | Treating every user declaration with the same spelling as approved |
| Temporary migration waiver | Existing fingerprint, owner, issue, expiry and removal condition | New sites borrowing the waiver, automatic renewal, or counting debt as approved |

Permanent architectural grants remain valid while their scope and evidence match. Performance grants include the benchmark that justified the bypass. Never infer intent from frequency of use, an old path allowlist, or an agent-generated annotation.

## 5. Detection and repair

1. **Index native origins.** Classify SoSIX/HAL intrinsics, SFFI declarations and registrations, libc/OS APIs, assembly or syscall sites, privileged hardware intrinsics, MMIO primitives and dynamic lookup. Track external declarations with unclassified effects separately. Keep pure foreign math contracts distinct from OS services. Treat unresolved foreign implementations as unknown until classified.
2. **Resolve candidates.** Use declaration identity after aliasing and macro expansion. In the editor, point to the originating source and expansion where available. In analytic mode, retain origin through lowering, inlining, generic specialization and backend-generated operations. A portable call to an approved public provider method is valid. A portable reference to its private native primitive is an error.
3. **Follow indirect paths.** Track function addresses, callbacks, tables, re-exports and provider registrations. Stop at approved public contract boundaries for consumer diagnostics, and separately audit their implementations. Join possible target sets conservatively. If a function pointer, dynamic lookup or JIT/interpreter registration has unknown targets, emit an unresolved finding and require a bounded registry, reviewed adapter or explicit external trust record.
4. **Report an actionable path.** Include rule ID, caller, resolved declaration, target/profile, shortest relevant dependency path, policy decision and replacement candidate. Group repeated transitive findings under the first repairable edge. LSP, CLI and MCP consume the same diagnostic record.
5. **Fix only equivalent calls.** A proven synchronous wrapper with identical flags, errors, handle ownership and blocking semantics may receive a quick fix. Changes involving partial I/O, async cancellation, allocator startup, native handles, mapping or interrupt context require review. When a facade lacks the operation, implement and qualify the provider operation first. For an approved site show its tag on request and suppress migration suggestions.

Example diagnostic: a portable configuration loader imports a helper under an alias. Its resolved target is a private file-open primitive. Lint points to the alias use, displays the target, and offers a SoSIX file-open replacement only if the same modes, ownership and errors are representable. The same primitive inside its tagged provider passes. A pure local function with the same name also passes.

## 6. Analytic build and native evidence

Use one verification plugin shared with lint for policy evaluation and reporting. Feed the analyzer the effective build graph, expanded HIR, MIR, native-registration tables and per-object origin maps. Cache by source, dependency summaries, target/ABI, flags, policy, extractor and toolchain identities. A changed callee summary invalidates affected reverse dependencies. A changed grant rechecks its consumers even when source bytes are unchanged.

| Lane | Evidence | Failure or limit |
|---|---|---|
| Portable closure | Compile and link portable roots with contract implementations supplied by test doubles and target host libraries hidden. Test native providers separately. | Undeclared link dependency fails. A successful hostless link covers the selected configuration. |
| Native artifact | Inspect pre-LTO object members and relocations for attribution. Inspect the post-link import table, libraries and link map for the shipped image. Resolve PE import aliases and decoration using the actual MinGW/MSVC ABI. Cover ELF, Mach-O and applicable WASM imports. | Inline syscalls and MMIO may have no external symbol. Check source/IR or reviewed assembly as additional evidence. Flag opaque native dependencies explicitly. |
| Execution paths | Check AOT, JIT registration, interpreter native-call tables, loader imports and plugin descriptors against the same grant set. Match the artifact digest when validating prebuilt plugins. | Dynamic lookup with an unbounded name set stays unresolved. A validated descriptor alone cannot establish the behavior of third-party native code. |
| Startup | Inspect pre-handoff and post-handoff reachability and disassembly. Exercise native CLI entry, script and SMF entry, tiny UI and bare-metal paths where supported. | Fail on unapproved early operations, reachability of a private early helper from ordinary code, new mandatory dynlibs, or capability granted to the pure launch plan. |

Tagging costs zero in delivered applications by keeping policy, inventories, proof receipts and source maps in external build artifacts. Runtime validation already required by a loader or an untrusted execution profile keeps its own contract and budget. Continued use of a static provider permits direct calls and inlining. Measure actual wrapper migrations independently of enforcement.

## 7. Formal verification

| Obligation | Mechanism | Acceptance evidence |
|---|---|---|
| Every accepted native edge belongs to an exact active grant. Narrowing a child policy cannot increase authority. Unknown origins cannot become approved through aliasing. | Lean model of the pure policy decision and inheritance functions. Connect it to the production evaluator through the existing source-refinement workflow. | Checked theorem identities and existing FormalStatus per obligation. Share golden decision vectors with bootstrap, lint and analytic evaluators. |
| Only the startup adapter may perform initial mapping before handoff. Normal entry cannot re-enter that adapter after handoff. Prefetch cannot execute an image. | Model entry, prefetch, mapping, ready, failure and handoff as a finite TLA+ state machine. Include multiple entries and failure/retry. Replay TLC counterexamples as SSpec scenarios. | Model hash, configuration bounds, transitions explored, invariant result and trace. A deliberately enabled illegal transition must produce a counterexample. |
| The compiled result corresponds to the checked graph. | Bind extraction receipts to source, target and native artifact. Check transformation edges where supported. Record foreign code, assembly and unresolved lowering as explicit evidence boundaries. | Use ModelProven, SourceRefined, BackendRefined or ArtifactVerified only at the level earned under the repository contract. Report TrustedBoundary, Unsupported, Stale or Failed as applicable. |

A TLC pass concerns the finite configuration exercised. A Lean theorem about the evaluator depends on supplied facts about operations and edges. Publish the extractor, assembly and external-code assumptions alongside the result. A missing required proof tool, a timeout or a stale receipt yields an incomplete analytic result. Keep policy compliance, inventory coverage and formal status as three separate report fields.

## 8. Migration and gates

| Step | Change | Exit criterion |
|---|---|---|
| 1. Inventory | Run the existing gate at a pinned revision per root set. Collect source-level and native candidates, compare against resolved symbols, assign owners. Include compiler tools, examples, tests, generated sources and native adapters as separately reported scopes. | Every candidate has an identity and disposition: approved, forbidden, pure false positive, temporary debt, or unresolved. Publish numerator and denominator per scope. |
| 2. Protect intended behavior | Review startup, CRT, loader, HAL and SoSIX grants with their actual owners. Record startup measurements and provider behavior before migrations. | A positive and a negative neighboring fixture for each grant class. Existing optimized startup passes with minimal closure. |
| 3. Prevent new debt | Enable the cheap checks and semantic lint. Compare sets of stable site fingerprints on PRs. Fingerprint owner, resolved target, operation and structural call-site anchor, tracking multiplicity. | A new violation fails even when a different violation disappears in the same PR. New or widened grants require review. |
| 4. Eliminate old debt | Fix ordinary callers in batches by operation, introduce missing public wrappers, then remove old exceptions and path-wide grants. | Each batch passes behavior and relevant performance tests. Scope moves to strict mode once its legacy and unknown sets are empty. |
| 5. Qualify release | Run all declared target/profile closures and required formal jobs. Include a coverage ledger for skipped targets and opaque artifacts. | Zero known unauthorized sites, zero migration waivers and zero unclassified sites for each qualified scope. Every approved site has a matching grant. Any excluded or externally trusted component is visible in the release claim. |

Treat a tool failure differently from a clean scan. A green single-host run cannot qualify other targets. Keep the existing shell gate during transition until semantic coverage has been demonstrated for each currently gated population.

## 9. Test cases and performance gates

| Fixture or benchmark | Expected result |
|---|---|
| Pure function named rt_example vs aliased foreign binding with neutral name | Pure passes and the unauthorized binding fails, including through a macro. |
| Copied startup tag, wrong target, wrong entry, expired waiver, raw handle leaked in public API | Reject with the relevant mismatch and source location. |
| Approved provider, native startup mapping, target SIMD lowering | Pass with correct provenance. Comparing release disassembly reveals no policy branch or forced dispatch. |
| Startup pure-plan I/O, post-handoff call back into early mapping, prefetch executes code | Fail reachability or model checks. Valid prefetch and failure/retry fixtures pass. |
| Assembly with no imported symbol, opaque archive, function pointer with an unknown target | Analytic build demands origin or trust evidence and reports incomplete coverage when absent. |
| MinGW vs MSVC imports, Darwin symbols, ELF archives, JIT/SMF bindings | Normalize to intended ABI identities. Wrong owner or unregistered binding fails. Run per supported architecture including x86-64, AArch64 and RISC-V where applicable. |
| Mutate grant, source, extractor, policy hash, target or linked object | Stale cached analysis/proofs cannot satisfy qualification. |
| Clean/no-op/one-file incremental compiler build, Phase 3 and Phase 4 bootstrap | Interleave identical builds with the local check enabled and disabled. Report wall time, CPU, peak RSS, cache state, median, p95 and variability. Investigate regressions against the 1% target. |
| Empty main, hello world, argv-only CLI, tiny TUI/GUI | Compare compiler and output startup separately. Record executable section sizes, dynamic dependencies and time to first useful action. Compare deterministic loadable sections with checks toggled on identical source. |
| Migrated hot paths | Benchmark representative file I/O, web/database workloads and SIMD or allocator loops touched by the change. Record latency and throughput against the direct implementation. |
| Lint, analytic and formal tooling | Report changed-file editor latency, cold/warm analytic wall time, proof replay time and peak memory separately. Keep these costs outside ordinary build and startup budgets. |

## 10. Delivery layout and order

Extend the current raw-runtime lint and tests first. Put the small grant comparison in shared compiler policy code; keep full graph logic, native inspectors and proof orchestration in the verification tooling. Put the reviewed SDN policy alongside repository architecture configuration and expose it to LSP via the same reader. Extend existing SoSIX and startup SSpec suites. Link the normative policy from the SoSIX design and startup architecture, and link proof obligations from the Lean verification contract.

Proposed user entry points are ordinary compilation for fast enforcement, `simple lint --host-access` for explanations and conservative fixes, and `simple build --profile analytic` for full evidence. Implement using existing CLI conventions after checking for flag/profile conflicts. Begin with one representative slice: regular file access in a portable caller, its legitimate SoSIX provider, and a legitimate early loader mapping. This slice exercises rejection, repair and preservation before repository-wide rollout.

### External design references

- [Chromium dependency checks](https://chromium.googlesource.com/chromium/src/+/refs/heads/main/buildtools/checkdeps/) — scoped rules and review of new dependencies.
- [Clang-tidy configurable function diagnostics](https://clang.llvm.org/extra/clang-tidy/checks/bugprone/unsafe-functions.html) — attach a reason and replacement guidance to a resolved operation.
- [TLC model checker](https://docs.tlapl.us/using:tlc:start) — finite-state model checking and its scope.
