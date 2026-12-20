# JIT and loader acceptance backlog

**Status:** OPEN; no acceptance package is marked complete.
**Date:** 2026-12-02, Asia/Seoul.
**Original authoring baseline:** `1e95d2b507077effd9839857aae08a75db62a6f9` (619 existing rows).
**Rebase baseline:** `831e162b236cacc4964d305069981802935e8acc` (633 existing rows).

This curated record registers the eight remaining integration and acceptance
packages in `todo_db.sdn`. It complements the
[selected combined design](../../04_architecture/compiler/optimization/simple_jit_loader_shared_linker_optimization_2026-12-01.md).
Source changes, authored scenarios, successful discovery and structural lint
do not establish actual native execution, performance, or release readiness.

## Acceptance specification owners

The six acceptance files are being authored in parallel and are absent from
the registration baseline. Their links identify the intended integration
owners; existence, runtime execution and generated manuals must be verified
at the final combined head.

| Key | Executable specification |
|---|---|
| execution | [execution_spec.spl](../../../test/03_system/compiler/jit_loader_acceptance/execution_spec.spl) |
| profile admission | [profile_admission_spec.spl](../../../test/03_system/compiler/jit_loader_acceptance/profile_admission_spec.spl) |
| loader | [loader_spec.spl](../../../test/03_system/compiler/jit_loader_acceptance/loader_spec.spl) |
| runtime link | [runtime_link_spec.spl](../../../test/03_system/compiler/jit_loader_acceptance/runtime_link_spec.spl) |
| observation | [observation_spec.spl](../../../test/03_system/compiler/jit_loader_acceptance/observation_spec.spl) |
| qualification | [qualification_spec.spl](../../../test/03_system/compiler/jit_loader_acceptance/qualification_spec.spl) |

## Remaining packages

### TODO739: usable runtime and source inventory

# TODO: (jit-loader-acceptance-runtime) Qualify a usable current self-hosted runtime and coherent bounded SCV reconciliation

Status: BLOCKED. Preserve the six exhausted native-build attempts and their
caches. Any renewed build run needs the separately authorized finite attempt
budget. Establish an identified current self-hosted CLI, valid source inventory
and coherent Git index observation; never combine batch membership from
incompatible live index versions or treat a stale CLI as current execution.
Scope: REQ-01, REQ-10, REQ-11, REQ-12 and REQ-14; execution, loader and
qualification specifications. Planning estimate: **1–3 hours for a bounded
first diagnostic/build-smoke attempt** after prerequisites and build capacity
are available. Total repair time is unknown until the cause is identified;
this is neither measured elapsed time nor an automatic multi-day allocation.

### TODO740: runtime acceptance and tooling gates

# TODO: (jit-loader-acceptance-gates) Execute the six acceptance specifications and validate CLI help manuals and affected core gates

Status: BLOCKED on TODO739. Run the intended scenarios against the final
source-matched runtime, retaining actual executed assertion/scenario counts,
outputs, producer identity and failed rows. Regenerate CLI help through its
canonical owner; generate and review mirrored Markdown manuals, then run
required compiler, library, MCP/LSP and direct-env guards. Do not replace a
failed or unavailable gate with a document-only PASS.
Scope: REQ-01 through REQ-14; all six specifications above.
Planning estimate: **1–3 hours for acceptance test authoring, review and
landing of the package**, contingent on usable tooling. Actual full-suite
execution is a separate obligation after the runtime is ready, with no
promised duration here. The estimate excludes native compilation, repairs,
implementation and full benchmark cohorts; it does not estimate completion
of the JIT/loader program.

### TODO741: RC73 crash and producer provenance

# TODO: (jit-loader-acceptance-rc73) Resolve exact RC73 producer provenance and verify the IfChain array indexing crash fix

Status: BLOCKED on an identified producer and renewed native build capacity.
The retained artifact mixes runtime-array length with raw-base indexing;
current source already records the expected array provenance. Identify the
bypassed or lost fact before changing a decoder. Execute a concrete enum
array-payload fixture, direct-array and tuple/pointer controls, nonrecursive
if/elif and canonical fib20. Retain actual output and executor receipts.
Scope: REQ-01 and REQ-14; execution specification and native regression
fixtures. Planning estimate: 2–5 working days, conditional on reproducing the
actual producer path; not measured elapsed time.

### TODO742: first strict native ABI and module closure

# TODO: (jit-loader-acceptance-native) Qualify the first strict native JIT lane with typed ABI recursion and demanded module closure

Status: BLOCKED on TODO739 and a qualified native provider/publication route.
Strict requests must execute their declared user-code scope natively or fail
explicitly, with actual native entries tied to published code. Cover mixed
typed arguments/returns, recursion, cross-module calls and required runtime
helpers; source labels or one compiled helper cannot qualify the process.
Scope: REQ-01, REQ-05, REQ-06, REQ-07 and REQ-14; execution, runtime link and
qualification specifications. Existing implementation owners TODO663 and
TODO664 cover shared JIR/typed-call work; this record owns final integrated
Simple-native acceptance rather than duplicating those tasks.
Planning estimate: 1–3 working weeks for the first qualified host lane.

### TODO743: concurrent published-code lifetime

# TODO: (jit-loader-acceptance-leases) Qualify race-safe executable generation leases and concurrent publication retirement

Status: OPEN; native acceptance depends on TODO742. Bind mappings, code/data,
metadata, callbacks, direct-call dependencies and exports to exact generations.
Exercise a reader paused during acquisition, active frames during replacement,
exceptions, retained handles, capacity exhaustion and failed-free retries.
Age alone must never authorize unmapping. Preserve the existing observer
lifetime contract. Scope: REQ-08, REQ-11 and REQ-14; loader and runtime link
specifications. TODO662 remains the EntryCell/version-state implementation
owner; this package owns integrated lifetime acceptance.
Planning estimate: 2–4 working weeks; not measured elapsed time.

### TODO744: compiler-free persistent cache reuse

# TODO: (jit-loader-acceptance-cache) Qualify compiler-free persistent native cache hits with precise semantic target and provider invalidation

Status: OPEN; execution evidence depends on TODO739 and TODO742. A validated
native closure must survive process restart and execute with zero frontend,
MIR/codegen or compiler-service initialization. Check source, dependency,
inlining, ABI, provider, runtime and CPU-feature changes plus partial writes
and stale negative entries. Path-keyed in-process bytes are not persistent
artifact admission. Scope: REQ-03, REQ-05, REQ-10, REQ-11 and REQ-12; loader,
runtime link and qualification specifications.
Planning estimate: 2–4 working weeks; not measured elapsed time.

### TODO745: real optimized execution and comparison cohorts

# TODO: (jit-loader-acceptance-optimized) Qualify real Optimized tier execution and retained Bun HotSpot comparison cohorts

Status: BLOCKED on TODO742 and safe publication/lifetime prerequisites.
Demonstrate new Optimized code compilation, linking, publication and actual
entry. Profiles remain advisory and cannot forge typed-MIR/deoptimization
proof. Correct identity, loss and clock semantics before using observations.
Run pinned same-host Bun and applicable HotSpot default/cache modes with
equivalent outputs, startup/warm-up/steady separation, raw cohorts, p95/RSS
and confidence intervals. No suite speed claim follows from a synthetic
receipt or geometric mean that hides failures. Scope: REQ-02, REQ-03,
REQ-04, REQ-09 and REQ-11; all six specifications. TODO660, TODO661 and TODO666
remain shared policy/session/profile convergence implementation owners.
Planning estimate: 3–6 working weeks after a usable native lane; not measured
elapsed time and not a promised performance result.

### TODO746: CPU and OS execution qualification

# TODO: (jit-loader-acceptance-platforms) Qualify exact 32-bit and 64-bit CPU OS ABI provider and product-profile execution cells

Status: BLOCKED on per-target runtimes, services and admitted native runners.
Maintain separate declared/emitted/linked/ABI/Fast/Optimized/OSR/performance
states. Cover 32-bit value/address semantics and OS publication/cache-sync
requirements, debug/release and constrained profiles. Emulated functional
results and object emission do not qualify native execution or speed. Keep
unavailable comparator/runner cells explicit. Scope: REQ-06, REQ-07, REQ-12
and REQ-13; qualification and runtime link specifications.
Planning estimate: several months for broad coverage, to be sized per exact
tuple and hardware availability; not measured elapsed time.

## Unfinished authentic acceptance gates

Passing source guardrails or contract-consistency scenarios does not complete
the native requirements. These obligations remain open even when placeholder
failures are removed from the qualification specification:

- TODO742: a true whole-scope native execution witness from the real executor,
  plus an actual controlled no-provider invocation proving strict refusal.
  Both authentic positive and negative coverage are required; a caller-supplied
  counter or a predicate that only names the intended scope is insufficient.
- TODO745: authentic issuer-backed Bun/HotSpot comparison evidence, including
  the retained correct-output cohorts and the applicable measured modes.
  A structural receipt/digest check does not establish a speed claim.
- TODO746: authentic issuer-backed target execution and product-composition
  evidence for each claimed target/provider/profile, including runtime closure
  and Phase 3/4 dependencies. A matrix entry or self-reported issuer string
  cannot establish those facts.

Future executable acceptance predicates must bind to these live authorities
before the corresponding TODO can close. Until then, the source contract
package and the full REQ native-completion verdict remain separate.

## Registration and lifecycle boundary

Rows TODO739–TODO746 are new integration/acceptance packages. Existing numeric
IDs, states and descriptions remain unchanged; shared implementation owners
TODO660–TODO666 are cross-referenced rather than renumbered or marked done.
The canonical table has eleven columns. Its LF-normalized database body is
sealed by `todo_db.xxh3_a29436bbece1239b.csm`, produced by the canonical
`scripts/check/reseal-sdn-crc32.shs` after the final rebase. This seal checks
byte integrity only; it does not prove native execution or task completion.
No cache or digest was forged, and no lifecycle reconciliation/mutation
command was run. These planning ranges overlap under parallel work and must not be summed
into a release promise. Closure requires the named acceptance evidence and
an explicit owning lifecycle decision.
