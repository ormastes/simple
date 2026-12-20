# JIT/loader plan and first-slice status

Date: 2026-12-01, Asia/Seoul. Target branch: `release/1.0.0`.

**STATUS: WARN — runtime and optimization acceptance blocked.** The complete
user-supplied architecture is saved verbatim with an appended Astra review.
The documentation milestone does not claim implementation of the full program.

## Saved design

Source: `C:/Users/yoon/Downloads/simple_jit_loader_hotspot_optimization_plan_design_architecture_2026-12-01.md`.
Original size: 105,763 bytes. Original SHA-256:
`4fd903e5408c806b95c73940e3281cd4edcff9265e66141b77be9d01e697baf2`.
The saved architecture begins with exactly those bytes; the dated update follows.
Historical review baseline: `ebfbdb137b53164332cf076e97df76fe6a82baf3`.
Astra source review: `ff25730c46f64d6198a15596eacd6f9ca413fb65`.
Integration base: `2cabf707dd7f6e6ed023117cf544e4c10ef5cfec`.
The relevant source owners were unchanged between the latter two revisions.

## Candidate implementation, not accepted

- Loader: allocation-free validation of an ordered disjoint symbol table,
  upper-bound lookup and original exhaustive fallback. Proposed ordered cost
  O(S + R log S) versus O(R*S); no measured runtime improvement is asserted.
- JIT: append existing variable facts directly in both consumers, preserving
  public fact-list API, exact fact order, rejection reasons and admission.
- SPipe: 9 loader and 5 JIT scenarios authored; **0 executed** in this session.
  Their manuals are authored, not generator-certified.
- Supplemental deterministic algorithm-model comparison: 100,036 cases,
  zero mismatches. This compares old/new algorithm models and supplies no
  Simple execution, backend or native test credit.
- Astra reviewed the restored source/spec candidates against the baseline:
  no P0/P1 found. Source remains local pending qualified execution and paired
  measurements; only documentation files enter this milestone PR.

## Runtime evidence and blockers

The normal `bin/release/<triple>/simple` executable was not installed. The first
inspected `C:/dev/keep/p4/bin/simple.exe` explicitly identified itself as a Rust
seed; it was not used for test or optimization evidence.

A pure-Simple Stage 2 compiler was located in the retained phase4 evidence:
`.../build_root/stage2/x86_64-pc-windows-msvc/simple.exe`, SHA-256
`658d1176189bcc0f07798c4498c157b95b6e19357818f465e4242f2c2f1607ee`.
Its accompanying provenance/admission/sanity receipts were inspected and its
actual bytes matched the recorded digest. It exposes `compile` and `native-build`,
not a full CLI test/check/optimizer runner. Its old source/runtime lineage is
separate from qualification of the current release source.

The explicit-source native Hello probe completed parse/MIR workers (one unit,
two workers, no failed modules) but codegen exited 1. Clang verification reported
`fatal error: 'stdlib.h' file not found` for both discovered generic Clang paths.
The log also reports workaround-ledger refresh rejection at
`scripts/bootstrap/run-retained-manual-command.shs:2` because the annotation does
not immediately precede the affected block. No Hello executable/run was obtained.

The host has an installed LLVM-MinGW toolchain with `include/stdlib.h`; no MSVC
SDK was found in the standard locations. A separate explicit-CC GNU-target probe
used its own preserved cache. After more than 12 minutes it still had no native
executable: parse/MIR completed, the log reported incomplete workaround coverage,
and codegen delegated to the source worker without further phase completion.
The supervisor stopped the owned process tree and preserved the cache and logs.
Outcome: TIMED_OUT, no native Hello output run and no qualification credit.

Raw attempts and caches are retained under the isolated lane's
`build/jit-loader-evidence/`; they are not release artifacts. The first interrupted
probe used incomplete checkout source roots and has no verification credit.
The concrete [toolchain/inventory blocker](../../08_tracking/bug/jit_loader_selfhosted_hello_toolchain_2026-12-01.md)
retains the reproducer and next evidence requirements.

The working and staged direct-env runtime guards passed. The tracked
`doc/06_spec` inventory contains zero executable `*_spec.spl` files. The SPipe
Simple review-capabilities tool reported not-yet-ported; its packaged Node
planner created a non-mutating review request (digest
`a83416b0d81184c8de92c1856db8c0d95407b567320db42be7e7183f5e17c698`).
This planning receipt is not protected review admission or a runtime PASS.

Required SPipe execution, optimizer guidance, compiler/lib/MCP/LSP checks,
interpreter integration smoke, docgen and paired time/RSS cohorts remain blocked
by a runnable qualified full toolchain/runner. No universal CPU/OS capability,
native tier promotion, cache correctness or Bun/HotSpot win is claimed.

## Integration boundary

Land the complete plan, TLDR and this candid status as documentation. Keep the
source/spec candidates local until real execution and paired measurements can
justify acceptance. Release tags/publication are outside this milestone.
The full requested optimization and CPU/OS program remains open.

## Continuation: source admission and final bounded probe

The preceding goal turn made progress by landing the plan and preserving failed
probes. This continuation checked the current candidates and fetched the release
branch, then collected two distinct new diagnostics. No scenario or performance
acceptance was executed, and no candidate source is landed.

**Attempt 5, warm coordinator with boundary tracing:** terminated with
`SCV-E-ADMISSION: untracked-membership-reconcile-failed`. Astra traced it to
`src/app/compiler_entrypoint/inventory_events.spl`. The inventory had been
captured before the sparse index was complete and retained 15,440 supposedly
untracked paths. Only the two candidate specs were currently untracked. The
reconciler attempted one Git command containing 15,438 removed paths and
894,537 command-line characters. A read-only reconstruction failed on Windows
with error 206 before Git ran. Adding the specs was not the direct cause.
Preserve the stale inventory and blobs. See the
[specific admission blocker](../../08_tracking/bug/scv_untracked_reconcile_windows_argv_2026-12-01.md).

**Routing correction:** Astra inspected the retained producer's bootstrap source.
The marked `run src/app/cli/native_build_worker.spl` command dispatches to a worker
entry linked into that executable. The earlier phrase "source worker" described
the command-line spelling and did not establish source interpretation. That
spelling does not establish a compiler-to-interpreter routing root cause.

**Attempt 6, in-process single-file route:** used the same identified producer,
installed LLVM-MinGW CC, GNU target, runtime bundle and preserved cache, with
`SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`, one positional Hello file, `--threads=1`,
boundary tracing and no-fallback settings. It reported one source, parse/HIR,
MIR optimization and AOP completion at about 35.8 s. The per-process trace then
recorded codegen at 285.442 s, a 738-byte AOT object at 299.861 s and link start
at 300.049 s. Runtime C compilation reached item 2 of 45 before the supervisor
stop. The object remains in the preserved producer-bound cache; no executable
or Hello output run was obtained. LLDB captured a sample with the main thread
in `WaitForSingleObjectEx` and worker threads sleeping. That sample does not
establish a deadlock or identify a responsible lock, scheduler or backend.
LLDB detached before the supervisor stopped the owned process tree. This was
an incomplete diagnostic build, not a natural successful compiler exit.

The sixth attempt ends this investigation's build-retry budget. No seventh
build is authorized by this report. Preserve `warm-trace.*`, `direct-trace.*`,
`direct-build-trace.*`, `direct-stack.*`, supervisor records and producer-bound
caches under `build/jit-loader-evidence/`. Further qualification needs completed
runtime linking and an identified self-hosted full CLI/runner. Continuing this
build investigation requires an explicitly extended retry budget. The original
full CPU/OS and optimization requirements remain unchanged.

## Code PR validation continuation

PR #13351 targets `release/1.0.0`; its source commit is
`48a84495ce5eb936551bcf0d2bed7b4f6dcb3957`, parent
`f538ac35fd5d14e9c8d0fb1981e38c50b6dbb22b`. It contains the bounded relocation
lookup and JIT fact-append candidates, 9 loader and 5 JIT scenarios, and companion
research/design/test inventories. Astra's exact-head review found no P0/P1
source/spec issue. The earlier local-only boundary above describes the earlier
milestone, rather than a claim that this later code PR has already passed.

The official RC71 full CLI was obtained without another native build. Its
SHA-256 is `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`;
release provenance identifies source `8d226d6a95bdcd854be5c912e1ffa54781485a84`.
The original matching library and assurance capsule were materialized into an
isolated Git fixture, without stubs. The existing direct interpreter child
produced one passing green body and one failing red body; an empty spec produced
no BDD receipt and receives no execution credit. Red exited 0, demonstrating why
exit status alone is insufficient. This validates only the direct-child evidence
path; the compiled parent runner still produced infrastructure errors. See
[the separate source discrepancy](../../08_tracking/bug/rc71_windows_spec_parent_mode_pins_2026-12-01.md).

For candidate execution, the fixture admits the exact compiler tree from
`48a84495ce5` and byte-identical candidate specs, with the original RC71 library.
Its local commit is `62d7251`; it is a diagnostic composition, not a current
full-source product qualification. Fresh `candidate48-loader` and
`candidate48-jit` logs/receipts are retained in `build/jit-loader-evidence/`.
Their results must account for all 9 and 5 declared bodies before execution
credit is given. Parent, native and performance evidence remain separate.

The four required `check` commands for compiler, library, MCP and LSP, plus the
MCP stdio interpreter integration command, were attempted on this full CLI.
All five exited 1 at `SCV-E-ADMISSION: untracked-membership-reconcile-failed`,
before their checking/test bodies. Their distinct `rc71-required-*` logs and
SDN outcomes remain retained. These are blocked checks, not PASS. The native
MCP smoke is not rerun past the exhausted six-attempt native-build budget.
No seventh native build, Rust-seed substitution, performance acceptance or
full CPU/OS qualification is claimed.

### Focused failures and concrete repair

The first focused runs completed HIR. The loader exited 1 at
`dict key not found: second`, before any completed example/BDD receipt. Astra
localized a pre-existing bucket read shared by baseline and candidate:
`by_symbol[owner] ?? []` throws on the missing index before coalescing. Minimal
inline probes reproduced that failure and successful direct/guarded access.
The repair initializes an empty typed bucket and reads it only after
`contains_key(owner)`. The original push/writeback remains. See
[collection diagnostics](../../08_tracking/bug/rc71_interpreter_collection_specs_2026-12-01.md).

The JIT run emitted `simple-bdd-v1` with 1 pass / 4 failures, 16 expectations;
all five named examples executed. The failing comparisons printed identical
text arrays because RC71's aggregate value equality does not implement array
comparison. Revised assertions check exact lengths and every ordered text
value with independent expected literals. The initial failures are retained;
they are not converted into passing evidence by inspection.

Fresh corrected runs use the same production interpreter's existing `-c` entry
with the complete spec source and actual production imports. The nested fixture
commit `29d1b79` admits the guard repair and corrected assertions. This avoids
re-copying thousands of snapshot files. It remains a diagnostic source
composition, with RC71 library and current compiler sources. Separate inline
green/red/empty controls must discriminate before accepting these receipts.
No copied implementation, mock type or reduced scenario count is used.

CI run `46610842792` checked 96 fast rows; its sole failing row was
`local-cache-formal-source-binding`, naming two fingerprint functions in
`src/compiler/80.driver/driver_build/incremental.spl`. Neither that file nor
`src/verification/cache_protocol` differs between this PR and parent `f538ac35`.
This is an unrelated existing binding failure, not a passing check. A local
Windows base-only gate reproduction was stopped after prolonged execution;
it produced no verdict and is not claimed as a reproduced baseline failure.
The complete source-bound native/performance gates remain unqualified.

### Retained Result-query compatibility gap

The corrected JIT inline run completed successfully: all five named examples,
wire 5 pass / 0 failures, 63 expectations, process exit 0. Do not rerun that
unchanged passing criterion. The corrected loader still exited 1 before a
completed example. Its `-c` wrapper discarded the detailed runtime error.

A bounded scalar probe isolated a further compatibility gap: a function returned
`Ok(dictionary)` and printed an after-call marker, then `result.is_ok()` failed.
Matching the same result's `Ok(parts)`/`Err(reason)` variants succeeded. A second
probe confirmed guarded bucket accumulation across a loop, returning the two
expected entries and values. No binary-search change was guessed from these
failures. Result convenience methods remain an open retained-interpreter issue.

The loader specs now inspect actual result variants with small typed match
helpers. Unexpected variants invoke the real SPipe `fail` function. All nine
original examples and 23 expected successful-path expectations remain; the
helpers neither replace the production partitioner nor inject ready results.
The new `rc71-resultmatch-inline-loader` run is a changed-spec retry. The previous
two loader failures and the initial JIT matcher failures remain retained.

Inline `-c` stages the payload inside `fn main()`, unlike a module-level `run`.
These are focused production-interpreter API assertions, not calibration of the
compiled parent runner or qualification of all module-level execution forms.
Paired inline controls still discriminate 1/0, 0/1 and absent evidence. The
negative control's exit 0 must continue to be rejected based on its failure wire.

### Accepted focused evidence and landing scope

The changed loader spec completed with all **9 named scenarios passing,
0 failures and 23 expectations**, process exit 0. The unchanged passing JIT
receipt records **5 scenarios, 0 failures and 63 expectations**, process exit 0.
A strict receipt validation matched every declared name in order, exact counts,
zero failures, completed process outcomes, and byte-identical production owners
and spec sources in the fixture. No example was dropped. Both source owners
match the files used by those runs. The compact
[evidence SDN](jit_loader_optimization_2026-12-01_evidence.sdn) records runtime,
source and log identities and every successful example. Large raw logs remain
in `build/jit-loader-evidence/`; they are not bundled as repository source.

Astra independently reviewed the exact implementation changes, result-match
helpers and element-wise assertions with no P0/P1 finding. Both required
working/staged direct-env guards passed. Earlier successful layout/whitespace
checks are retained; no passing test was repeatedly executed. The latest release
fetch advanced to `2b4cc792de4`; the two source owners and four directly consumed
linker/optimizer owners were unchanged from `f538ac35` at that observation.

**Focused result: PASS (14 scenarios / 86 expectations). Full readiness:
WARN / unqualified.** The compiled parent runner, module-level current-product
qualification, core/MCP/LSP checks, native MCP smoke, measured time/RSS tradeoffs,
strict native JIT routing and complete CPU/OS matrix remain open or blocked as
described above. The performance objectives have not been accepted by these
functional receipts. A fresh native build was not attempted beyond the existing
six-attempt cap. Manual companions are hand-maintained, not docgen-certified.

This is a reviewed correctness/refactoring slice for the user's requested
`release/1.0.0` code landing. It does not complete the full optimization program
or promote a release artifact. Subsequent qualification must use the same honest
separation between interpreter, native, parent-runner and performance evidence.
