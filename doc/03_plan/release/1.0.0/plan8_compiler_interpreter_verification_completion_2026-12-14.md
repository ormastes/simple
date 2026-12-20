# Plan 8: Simple compiler and interpreter — verification completion plan

> **Saved Plan Baseline:** `ormastes/simple`, `release/1.0.0` @ `87a02954c01285e2d0e30d6c5e6dc80b6ba0d8d8` (synced 2026-12-14 KST)  
> **Carbon Review & Replan Companion:** [plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md](plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md)  
> **Carbon Architecture:** [compiler_interpreter_verification_completion_carbon.md](../../../04_architecture/compiler/compiler_interpreter_verification_completion_carbon.md)  
> **Carbon Detail Design:** [compiler_interpreter_verification_completion_carbon_2026-12-14.md](../../../05_design/compiler/compiler_interpreter_verification_completion_carbon_2026-12-14.md)  
> **System Test Plan & Agent Tasks:** [System Test Plan](../../sys_test/plan8_compiler_interpreter_verification_carbon.md) · [Agent Tasks](../../agent_tasks/plan8_compiler_interpreter_verification_carbon.md)  
> **Master Plan Linkage:** [unresolved_todo_bug_resolution_plan_2026-12-11.md](unresolved_todo_bug_resolution_plan_2026-12-11.md)  
> **Completion Report (populated in Wave 7):** [compiler_interpreter_verification_completion_2026-12-14.md](../../../09_report/compiler_interpreter_verification_completion_2026-12-14.md)

---

# Simple compiler and interpreter — verification completion plan

**Target:** `ormastes/simple`, `release/1.0.0`  
**Date:** 2026-12-14 (KST)  
**Scope:** compiler frontend, HIR, type/effect analysis, strict no-GC ownership and short borrowing, MIR, optimizers, interpreter, JIT, native CPU backends, ABI/runtime, loader/linker, self-hosting and incremental builds.  
**Document status:** proposed implementation and verification plan; repository evidence sampled, not a new test execution or qualification receipt.

## 1. Decisions and completion criteria

1. Keep Simple's existing short, synchronous, non-retaining borrow semantics. Do not introduce general Rust-style lifetime parameters or widen a loan to make an existing program compile. Retain unique/shared/weak ownership and owned handles/leases as separate concepts. Do not alter existing syntax, defaults or supported memory profiles without a reviewed language change.
2. Use the existing SSpec framework for unit, integration, system and regression cases. Extend existing specs and owners before creating new ones. Maintain a single canonical expected-behavior oracle across supported engines, not a backend-specific rewrite of semantics.
3. Use the P3 pure-Simple debug compiler for implementation, reproduction, most language tests and formal bindings; only require P4 for release optimization, packaged/dynamic runtime closure, exact installed artifact behavior and final release gates. A P3 pass cannot be silently relabeled P4.
4. Use Lean 4 for safety and semantic preservation, TLA+ for finite concurrent/stateful protocols, differential execution for implementation parity, Spy/SKLEE for scoped runtime observations, and independent numeric/ABI oracles where appropriate. These are complementary evidence, not interchangeable.
5. Never close a bug or verification TODO based solely on source review, a green compile, a generated document, an unexecuted model, a seed-only pass, a skipped backend, or a test that executed zero assertions. Record exact phase, source, runtime, target, backend and evidence.
6. No normal-build loading of Lean, TLC, solver, test runner or verification plugins; expensive monitoring is diagnostic/opt-in. Protect build speed, native performance, RSS, allocation, and storage budgets.

**Definition of done:** all applicable language contracts have reviewed, non-vacuous executable SSpec cases; required supported-engine parity is green at a pinned source and artifact; formal obligations are discharged at their stated claim level; current defect and TODO rows agree with evidence; P4 release-specific gates pass for advertised products. Unsupported targets or profiles are explicit, not implied successes.

### 1.1 Evidence boundary

This document interprets “TLS verification” as **TLA+ / TLC model checking**, not network TLS. It gives proposed targets and filenames, not assertions that those tests already exist. The repository was inspected through GitHub; no compiler, Lean or TLC jobs were launched by this document author. Existing recorded passes below are scoped historical evidence.

## 2. Reuse existing implementation and verification infrastructure

| Area | Existing repository location / evidence | Next action |
|---|---|---|
| Borrow checker | [55.borrow/borrow_check/mod.spl](https://github.com/ormastes/simple/blob/release/1.0.0/src/compiler/55.borrow/borrow_check/mod.spl), nll, borrow_graph, call_loans, ownership_flow and typed HIR preflight | Audit current enforcement entrypoints and consolidate tests around canonical place/loan facts |
| HIR ownership SSpec | [hir_ownership_preflight_spec.spl](https://github.com/ormastes/simple/blob/release/1.0.0/test/01_unit/compiler/borrow/hir_ownership_preflight_spec.spl) | Execute pending source-to-HIR scenarios on admitted P3, supplement missing controls |
| System borrowing SSpec | [borrowing_spec.spl](https://github.com/ormastes/simple/blob/release/1.0.0/test/03_system/feature/usage/borrowing_spec.spl) | Check active language profile semantics, upgrade any stale fixtures |
| Resource pinning | [resource_borrow_pinning_spec.spl](https://github.com/ormastes/simple/blob/release/1.0.0/test/01_unit/compiler/resource/resource_borrow_pinning_spec.spl), foreign_call_borrow_origin_spec, resource_move_while_borrowed_spec, resource_pinning_lifetime_spec | Reuse focused 20/20 recorded checks, add native runtime pinning evidence |
| Borrowed slices | [TODO 1142 verified CAS short-borrow spec](https://github.com/ormastes/simple/blob/release/1.0.0/doc/06_spec/01_unit/compiler/borrow/verified_cas_short_borrow_non_escape_spec.md), [rc.76 compatibility note](https://github.com/ormastes/simple/blob/release/1.0.0/doc/08_tracking/bug/rc76_borrowed_slice_len_bootstrap_compat_2026-12-13.md) | Verify source fixes using new compiler, remove workaround only after minimum producer version changes |
| Ownership formal model | [OwnershipFlow.lean](https://github.com/ormastes/simple/blob/release/1.0.0/src/verification/ownership_flow/src/OwnershipFlow.lean) | Extend proof of CFG transfer, alias/loan and source checker refinement |
| Manual & GC pointer proofs | [ManualPointerBorrow.lean](https://github.com/ormastes/simple/blob/release/1.0.0/src/verification/manual_pointer_borrow/src/ManualPointerBorrow.lean), `src/verification/gc_manual_borrow/` | Extend existing state model; retain distinction between GC root and manual ownership |
| MIR translation validation | `src/verification/mir_opt_tv`, `mir_dce_tv`, `mir_cse_tv`, `mir_algsimp_tv`, `mir_isel_tv`, `mir_regalloc_tv` | Expand verified fragments and bind actual pass inputs/outputs; no claim of whole compiler proof |
| TLA+ | `spec/tla/BuildRunner.tla`, `BuildRunnerProd.tla`, `ProviderLoader.tla`, `FileLockProtocol.tla`; `src/verification/host_access/tla/StartupHostAccess.tla` | Reuse existing build/provider models; add ownership and execution transition models where missing |
| Formal binding | [scenario_property_bindings.md](https://github.com/ormastes/simple/blob/release/1.0.0/doc/05_design/infra/sspec/scenario_property_bindings.md) | Extend `ScenarioPropertyRegistryV1` and SDN sidecars, not grammar or parallel assurance system |
| Tooling | [verify CLI](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/verify/main.spl), FV2, TLC trace replay, SPipe and Caret | Register exact model IDs, receipts, counterexample handling and freshness |
| Qualification | [scenario quality acceptance report](https://github.com/ormastes/simple/blob/release/1.0.0/doc/09_report/scenario_quality_evidence_acceptance.md) | Reuse axiom audit and trace machinery; verify real TLC and admitted compiler, not merely fixture outputs |

### 2.1 Priority defects to reconcile with current bug/TODO DB

These are examples, not an exhaustive current count. Requery effective shard and legacy merge before assignment. Never reopen closed rows solely because a historical report exists.

| Item | Recorded evidence / status | Required closure evidence |
|---|---|---|
| resource_borrow_pinning_not_enforced_2026-08-07 | P2 verification pending; 20/20 static focused tests reported, runtime pinning not fully established | Actual P3 native foreign-call lifecycle and pin/release counts, both success/failure paths; declared safe policy |
| owned_lease_short_view_static_contract_gap_2026-10-21 | Companion document reports open, source-progress only; authoritative shard not located in sampled inspection | Fresh short region per access, imported callback contract, owner retention and cleanup; reconcile DB presence/status |
| TODO 1142 | CAS false short-escape workaround/spec | Verify copied-result nonescape plus real escape rejection using P3, review canonical ownership API not a local bypass |
| rc76_borrowed_slice_len_bootstrap_compat_2026-12-13 | Source fix present, old producers need workaround | Verify borrowed slices on new producer; published minimum baseline upgraded before removal |
| seed_native_inline_if_else_or_chain_false_2026-11-27 | P1 verification pending; suspected expression issue identified as bool ABI, scoped tests reported | Seed rebuild plus original native fixture and both bool return values; no leftover workaround on admitted lane |
| stage2_new3_native_build_worker_av_c01_2026-11-07 | P1 verification pending; scoped ARM64 native evidence recorded | Original Windows Stage-2 native cohort with fixed seed or reviewed common-platform closure policy; record remaining host-specific risks |
| item5_native_object_resource_growth_2026_10_14 | P1 verification pending; focused ARM64 47/47 reported | Full sharded native workload and peak aggregate/worker RSS budgets |
| native_enum_nil_payload_pattern_2026_10_11; native_u8_array_ne_compares_reference_2026_10_25; me_method_receiver_field_write_lost_native_2026-11-09 | Closed Dec 11 according to sampled shard closure records | Retain regression corpus; do not count as unresolved work |

Source records: [pinning shard](https://github.com/ormastes/simple/blob/release/1.0.0/doc/08_tracking/bug/db/resource_borrow_pinning_not_enforced_2026-08-07.sdn), [lease gap](https://github.com/ormastes/simple/blob/release/1.0.0/doc/08_tracking/bug/owned_lease_short_view_static_contract_gap_2026-10-21.md), [bool ABI shard](https://github.com/ormastes/simple/blob/release/1.0.0/doc/08_tracking/bug/db/seed_native_inline_if_else_or_chain_false_2026-11-27.sdn).

## 3. Test architecture and authoring contract

```text
normative clause / requirement ID
  -> feature + bug/TODO ID (SDN)
  -> SSpec case ID + input fixture + independent expected result
  -> unit / integration / system parameter matrix
  -> Lean property ID and/or TLA model/invariant ID (where applicable)
  -> bound source ownership / state projection / required writers
  -> execution + formal + performance receipts
  -> TestDB / feature DB / bug DB / TODO DB / Caret traceability gate
```

Use executable spec sources under `test/01_unit`, `test/02_integration`, `test/03_system`, and smoke fixtures under the existing test hierarchy; generated Markdown under `doc/06_spec`. No executable .spl copies in the documentation directory. Follow existing SSpec naming, `@req` and `@cover` conventions, using stable registered IDs rather than the provisional IDs in this document if a feature already exists. Reuse common fixture builders, native probe launcher, event comparator and typed property registry.

Each case records setup, action, independent oracle, expected diagnostic (if negative), applicable variants, source owner, coverage targets, risk, expected assertions/events, elapsed limit and failure artifact. Assert nonzero discovery/execution; calibrate with deliberately false assertion and expected nonzero exit. Never use printed “PASS” as an oracle. An expected rejection requires the correct error (not timeout/crash), no entry side effect and a positive control.

**Test layers:** U = pure algorithm/instruction/data structure unit spec; I = real producer pipeline/interface integration; S = full language observable SSpec; D = differential execution; P = generated property/fuzz with deterministic seed; M = targeted mutation/negative-control. All can use SSpec as the organizing layer.

## 4. Language frontend, HIR, type and effect test catalog

| Contract group | Unit tests (precise oracle) | Integration/system scenarios | Formal link |
|---|---|---|---|
| FE-01 lexical structure | Indent/dedent, UTF-8 byte/column, comments, escaped literals, number boundaries, EOF, malformed input | Parse complete modules and generated formatting round-trip; exact diagnostics and spans | L-FE-01 |
| FE-02 parse precedence | Binary/unary operators, nested calls/indexing, comparison chains, optional syntax, generic disambiguation | Compare parser modes/caches on grammar corpus; ambiguous valid and invalid fixtures | L-FE-01 |
| FE-03 error recovery | Recovery progress, malformed indentation, incomplete operator, no infinite loop | Multiple independent errors; LSP/parser consistent diagnostics; reject invalid source | L-FE-02 |
| FE-04 module resolution | Namespace, imports, alias, visibility, cycles, physical owner; cache hit/miss | Multi-package project, reexports, duplicate names, path changes, strict/legacy boundary | L-HIR-01 |
| FE-05 macros/AOP | Hygiene, expansion order, source mapping, declared pointcut match | Same trace after interpreter/native execution, repeated incremental rebuild, no silent omission | L-HIR-02 |
| HIR-01 lowering | Every AST variant -> correct typed HIR or explicit unsupported diagnostic | Real source forms, captured variables, trait method calls, operator resolution | L-HIR-01/02 |
| TY-01 type inference | Constraint solver, occurs check, generic instantiation, no unconstrained value leak | Generic multi-module APIs with successful/unsuccessful instantiation | L-TY-01 |
| TY-02 ADT and options | Enum payload, tags, exhaustive match, None/Some/Result, union refinement | Nested payload and pattern matching across modes, known historical nil bug corpus | L-TY-02 |
| TY-03 value semantics | Copy vs move, record/tuple/array/dict extraction, assignment, nested mutation | Distinct value objects preserve declared semantics across engines; deterministic collection order where specified | L-TY-02 |
| TY-04 traits and dispatch | Coherence, overload ambiguity, bound method and closure signatures | Generic trait dispatch, named/aliased calls, imported signatures | L-TY-01 |
| TY-05 numeric semantics | Width/signedness, overflow policy, casts, float/NaN policy, bit ops | Boundary values and expected errors across interpreter/JIT/native | L-MIR-02 |
| EF-01 effect inference | Fixpoint monotonicity, returned alias vs copied result, callee summaries | Local/imported/unknown effects; fail closed on stale, forged or missing contracts | L-BOR-05 |
| EF-02 async/capture | Capture classification, suspension effects, checked synchronous callback slots | Async/coroutine boundaries; retained callback and unknown FFI rejection | L-BOR-06, TLA-02 |
| FE-06 feature profiles | strict/legacy, no-GC, GC, sync/async profile selection | Same source under applicable modes with explicit expected policy; no accidental loosening | L-BOR-08 |

Add parser property generation using grammar-aware valid trees plus independently perturbed invalid cases. Compare parsed normalized AST against generator intent, not merely parser round-trip. For errors, assert bounded progress, stable code/span and absence of unintended effects. Preserve minimal reproductions in the bug corpus.

## 5. Short-borrow and ownership execution test catalog

Do not reinterpret unavailable semantics as failures: tests of unique/shared/weak sigils and explicit move/copy must follow current strict no-GC spec; legacy mode tests assert its documented compatibility behavior. The following list represents contract families and parameterized cases, not an estimate of number of existing tests.

| ID | Positive control | Negative control / oracle | Level |
|---|---|---|---|
| BOR-01 | Multiple reads on same shared place | Exclusive loan while shared active rejected | U I S |
| BOR-02 | One exclusive loan, sequential uses | Two overlapping exclusive loans rejected | U I S |
| BOR-03 | Last-use NLL retirement permits next loan | Earlier conflicting use while prior loan live rejects | U I P |
| BOR-04 | Independent fields and proven distinct constant indices | Ancestor/descendant overlap, unknown index overlap rejected when required | U I S P |
| BOR-05 | Whole owner remains usable after non-retaining call | Call-wide argument alias conflict, including receiver aliases | U I S |
| BOR-06 | Forwarded short view within original boundary | Widened boundary, shared-to-exclusive promotion rejected | U I S |
| BOR-07 | Return independent scalar or genuinely owned copied result | Return raw alias, tuple/record/enum/Result wrapping loan rejected | U I S |
| BOR-08 | Local nonescaping temporary | Store into longer-lived field/global/heap/container rejected | U I S |
| BOR-09 | Verified synchronous callback may use view while live | Retained/unknown closure, function value, indirect contract leak rejected | U I S |
| BOR-10 | End loan before await/yield | Active short loan across suspension rejected | U I S |
| BOR-11 | Move/drop after last use | Move, drop or release while loan live rejected | U I S |
| BOR-12 | Exclusive arms with early return | Moved value read on any continuing path rejected | U I S P |
| BOR-13 | Refill dominates every loop iteration | Move twice across backedge, conditional continue missing refill | U I S P |
| BOR-14 | Move then unconditional break | Treat break as false backedge or accept moved read after exit prohibited | U I S |
| BOR-15 | Refill moved field before parent read | Parent read after partial move; unrelated write cannot revive | U I S |
| BOR-16 | Reborrowing with exact projection and parent relationship | Use parent during conflicting delegated exclusive view, stale alias | U I P |
| BOR-17 | Local/imported checked `read-short` / `mutate-short` incl. named args | Unknown/ambiguous or wrong-origin imported contract, missing receipt, stale signature rejected | U I S M |
| BOR-18 | Proven foreign non-retaining call + runtime pin | Unqualified foreign call, unpin too early, drop during call prevented | U I S |
| BOR-19 | Pin remains across reentrant synchronous callback | Parent release/reuse during callback not admitted | I S M |
| BOR-20 | Fresh view for each access to owned lease | Store/return/capture/suspend view, misuse after revocation | U I S |
| BOR-21 | Owner lease retained across lawful boundary; each view short | Lease token mistaken for view or reused after release; stale generation rejected | U I S |
| BOR-22 | Normal/early return and recoverable error cleanups | Duplicate/missing drop counters; cleanup cannot depend on explicit normal return | U I S M |
| BOR-23 | Shared retain/release and weak upgrade before final drop | Upgrade after destruction, underflow, double free; test actual runtime profile | U I S |
| BOR-24 | Thread transfer allowed only for declared transferable owners | Nontransferable loan/token across threads rejected; do not promise unsupported atomic lease | U I S |
| BOR-25 | Borrowed array .len()/index with current producer | Correct MIR receiver; no false escape on copied Result; true alias returns reject | U I S D |
| BOR-26 | Strict entry/dependency preflight before body executes | Cache/SMF/backend direct entry cannot bypass strict ownership policy | I S M |
| BOR-27 | Empty/unreachable CFG, valid block IDs | Duplicate local/block IDs and absent critical types fail closed | U I P |
| BOR-28 | Correct diagnostics and minimal suggested repair | Wrong error, crash/timeout, skipped assertion or entry event is failure | U I S |
| BOR-29 | Legacy source that is valid under its profile | Strict-mode checks cannot be disabled or downgraded by import/alias | I S M |
| BOR-30 | Budget met by normal valid workload | Exhausted work limit yields explicit not-admitted outcome, not unchecked success | U I S |

### 5.1 How to exercise the checker (not only helper functions)

- U: create typed places, CFGs, loans and effect summaries directly; assert precise transfer state, rejection code, live-set and conflict pair. Use a small independent reference solver for generated CFGs.
- I: parse real source and run HIR/effect preflight and MIR checker, inspect emitted diagnostics, then run legal programs and verify output; negative cases must never reach an observable entry marker.
- S: compile and execute real programs with ownership-aware resource counters in the user-facing CLI, with interpreter/JIT/AOT paths that claim support. Assert resource lifetime using Spy diagnostic traces where available, not just a successful exit.
- For FFI use a deterministic in-process test provider with declared read/non-retaining and mutate/non-retaining contracts. Include success, error, callback, and attempted release while borrowed. Count acquire/pin/unpin/drop and preserve order, keeping all fixtures controlled and local.
- For lease views assert fresh epoch/region for sequential accesses, invalidate on normal and error paths, and verify rejection of escape at compile time. A runtime revocation-only mechanism does not prove static prohibition.
- For short-borrow performance compare accepted code with equivalent direct access. Check emitted MIR/assembly for unnecessary retain/release or monitor calls; measure compile-time and run-time overhead on same host/artifact.

## 6. MIR, optimization and native code generation tests

### 6.1 MIR/optimizer unit and integration contracts

| ID | Test cases | Oracle |
|---|---|---|
| MIR-01 | Block identity, terminator, graph edges, phi/predecessor or block arguments as applicable | Valid IR checker; malformed IR rejected before emission |
| MIR-02 | All typed operations, signed/unsigned, casts, literal width, float semantics | Independently calculated bit-vector/numeric golden results |
| MIR-03 | Branches, switch, nested loop, break/continue, early return | Exact result and side-effect event sequence |
| MIR-04 | Optional/Result/enum/tagged payload, nested match, destructuring | Tag, payload type, selected arm and lifetime |
| MIR-05 | Collection indexing, length, copied slices, bounds and errors | Value, bounds behavior, no stale alias |
| MIR-06 | Closure/callback calls, captures, named/default args, indirect signatures | Correct callable identity, arity, order, result |
| MIR-07 | Mutable receiver and field writeback, siblings, nested aggregates | Explicit expected state; no lost or unintended aliasing update |
| MIR-08 | Trait/generic calls, specialization, dispatch | Correct instantiation and owner identity |
| MIR-09 | Async state/resume/drop, cooperative schedule points | Trace equals specified transition sequence for scripted schedule |
| MIR-10 | Ownership facts preserved through lowering and optimization | No unsafe transformation introduced; drop and loan witnesses validated |
| OPT-01 | Constant folding and copy propagation, including signed overflow policy | Pre/post defined-behavior equivalence |
| OPT-02 | DCE with observable call/store/trap, used and unused results | Preserve observables and required cleanup |
| OPT-03 | CSE with memory mutation and aliasing | No stale load across invalidation; valid pure duplicate eliminated |
| OPT-04 | Algebraic simplification, reassociation, division and floating-point restrictions | Exact semantics or explicitly permitted approximation |
| OPT-05 | CFG simplify, branch fold, loop-invariant motion | Same reachable behavior and error/cleanup ordering |
| OPT-06 | Bounds-check elimination and range facts | Eliminate only proven-safe checks; boundary invalid inputs still reject |
| OPT-07 | Escape analysis, stack allocation, scalar replacement | No lifetime extension, invalid stack escape or lost cleanup |
| OPT-08 | SIMD legalization and scalar fallback, tails, alignment | Bit-exact or spec-tolerant scalar/vector parity |
| OPT-09 | Inlining/devirtualization, macro/AOP effects | Observable behavior and call contract unchanged |
| OPT-10 | Register allocation / instruction selection validators | No conflicting live registers, correct flags/widths/spills/calls |

### 6.2 Native ABI and backend matrix

| ID | Test family | Verification method |
|---|---|---|
| CG-01 | Bool i8 / declared platform ABI, signed/unsigned extension, zero/nonzero | Independent C ABI fixture and actual native execution; both bool values plus neighboring register values |
| CG-02 | Integer/float arguments and returns, register vs stack placement | Host compiler harness, calls both directions |
| CG-03 | Struct size/alignment/offset, tagged unions, by-value/by-reference returns | Compare with independently compiled host layout fixtures; round-trip values |
| CG-04 | Optional/Result and nil/unit variants | Interpreter/native golden corpus, drop counters and payload values |
| CG-05 | Array/dict/string ABI, UTF-8 and address-vs-value equality | Correct semantic values, not pointer identity; array comparison regression |
| CG-06 | Function pointer, closure, callback and method receiver | Real callable invocation, signature mismatch diagnostic, field writeback |
| CG-07 | FFI error codes, out parameters, borrowed arrays, pin and cleanup | Deterministic provider; count writes, bounds, lifetime and result |
| CG-08 | Calling conventions, platform name mangling and symbols | ELF/Mach-O/COFF object inspection and fresh host execution |
| CG-09 | Relocations, sections, internal/external linker, dynlib vs static | Known symbol graph and independent linker where compatible; run output |
| CG-10 | Unsupported backend/profile/target | Explicit diagnostic; no silent interpreter fallback in strict qualification |
| CG-11 | JIT ABI and interpreter/native call boundaries | Preserve values/state and observable call counts on both sides |
| CG-12 | Codegen deterministic under same input/config | Normalized IR/object reproducibility; allow explicitly documented nondeterministic metadata only |
| CG-13 | Large-module worker, spill and object spool | Correct output; budgeted aggregate RSS, worker lifetime, disk use |
| CG-14 | Native assertion, failure path and exit code | Deliberately failing control must exit nonzero; expected diagnostic required |
| CG-15 | Cross-architecture SIMD and numeric instructions | Scalar goldens, architecture feature availability, no unsupported instruction execution |
| CG-16 | Runtime symbol closure and loader lifecycle | Clean host deployment, actual loading, cleanup, unsupported features fail closed |
| CG-17 | Native fault during provider call or build worker failure | Defined diagnostic/error and cleanup, never publish partial artifact |
| CG-18 | Original phase-specific compiler regressions | Run source fixture through appropriate P1/P2/P3/P4 ladder, record producer identity |

Do not claim verified native code merely from a Lean proof over idealized MIR. Use concrete validator bindings, independent backend outputs and native execution. For LLVM within supported scope consider Alive2 `alive-tv` for intra-procedural LLVM IR transformations; record versions, unsupported results and assumptions. It does not prove Simple-to-LLVM lowering, runtime ABI, whole-program/inter-procedural behavior or Cranelift.

## 7. Interpreter/JIT quality catalog and differential protocol

| ID | Interpreter/JIT test | Oracle |
|---|---|---|
| INT-01 | Lexical scope, shadowing, closures, recursive calls | Independent expected result, callable count |
| INT-02 | Mutating method, struct assignment, collection extraction | Exact final observable object values |
| INT-03 | Short-borrow preflight and strict dependency enforcement | Same accepted/rejected diagnostics as applicable compiler mode |
| INT-04 | HIR/MIR interpreter semantic parity | Same result, typed errors, normalized trace |
| INT-05 | Macro expansion, AOP advice and exception/error path | Expected order; never silently skip supported behavior |
| INT-06 | Generic/trait/enum/option operations | Golden results with full data payload |
| INT-07 | REPL and session state | Earlier side effects exactly once, reset semantics, failed submission isolation |
| INT-08 | Module load/cache/private imports and reload | Scope, cache invalidation, no stale definition |
| INT-09 | Async/threads/actor scheduling for supported profile | Scripted schedule and invariant set; do not compare arbitrary scheduling order |
| INT-10 | Runtime memory/resource accounting | Balanced acquire/release, stable RSS on bounded soak |
| JIT-01 | Hotspot threshold, compile exactly as intended | Engine receipt proves actual JIT path and no false fallback |
| JIT-02 | Hot-loop state transfer, guard failure, exit/deoptimization if supported | Interpreter-equivalent state and event sequence |
| JIT-03 | JIT calls to native providers and interpreter routines | Correct ABI and return values, no double side effects |
| JIT-04 | Cache generation invalidation and code reload | New code used when required; old generation retained only while live |
| JIT-05 | Unsupported or failed JIT compilation | Explicit policy and safe permitted fallback; strict test treats fallback as not-tested |
| JIT-06 | Repeated compilation/code eviction and concurrent execution | No stale code pointer, bounded code cache, actual progress |

### Differential runner (proposed reusable integration helper)

1. Build one canonical source fixture with explicit input, expected observables and allowed engine list.
2. Pin source and producer digest. Run each mode in isolated temp state with controlled clock/random seeds/provider and the same profile/target capability. For timing/IO nondeterminism use deterministic adapters.
3. Capture actual selected engine/backend (not requested label only), exit, diagnostic IDs, typed output, stderr, effect trace, external calls, resource lifecycle and compiler/runtime identities.
4. Normalize only unspecified data (temporary paths, timestamps, intentionally unordered collections); preserve semantic ordering, exit/result and events. Floating-point tolerance must come from the language contract; exact operations compare bits where specified.
5. Compare each mode to independent oracle then compare modes pairwise. Interpreters are useful references but can share bugs with native. No implicit CPU/interpreter fallback for backend qualification.
6. Save minimal counterexample and first divergent phase (AST/HIR/MIR/pre-post opt/target ABI/runtime), link to bug DB, and add permanent regression plus negative control.

| Mode/producer | Intended evidence |
|---|---|
| P1 Rust seed interpreter | Bootstrap/seed compatibility only |
| P2 bootstrap compiler | Producer and phase ladder checks |
| P3 pure-Simple interpreter | Primary self-hosted language semantics |
| P3 MIR interpreter | Lowering equivalence where exposed |
| P3 JIT | Verify actual hot execution and transitions where supported |
| P3 LLVM AOT debug | Native semantic and ABI qualification, most source closure |
| P3 Cranelift AOT debug | Same contract on supported hosts; unsupported explicitly recorded |
| P4 release LLVM / other advertised backend | Optimization, packaged/runtime/linker and final artifact behavior |
| P4 release JIT/interpreter if advertised | Release profile parity and installed CLI behavior |

Use pinned runtime/standard library per engine. P3 host-CPU debug checks should cover almost every ordinary compiler/interpreter defect; do not wait for P4 solely for convenience. Use P4 or the specific seed only if the defect depends on that phase, runtime, optimizer, native artifact, ABI or distribution scenario.

## 8. Runtime, loader, incremental build and stress validation

| ID | Case family | How to verify |
|---|---|---|
| RT-01 | Unique drop, shared/weak retain semantics | Count deterministic object lifetime events from normal/early return and error paths |
| RT-02 | GC roots/barriers for GC profile | Small heap with forced collection; live root survives, released object eligible; no claim about unsupported GC behavior |
| RT-03 | Allocation scope/escape, text/array/enum runtime ABI | Ownership-aware small traces; native and pure-Simple runtime vs seed differential |
| RT-04 | Repeated workload bounded allocation | Spy RSS/allocation snapshots; distinguish live bytes, retained caches, and high-water mark |
| LD-01 | Dynamic providers generation, matching ABI, active handle | Integration load/rollback/swap; cannot unload generation while retained |
| LD-02 | Symbol visibility, missing/duplicate symbols and relocations | Linker goldens, independent host linker if relevant, negative diagnostics |
| CACHE-01 | Cold/warm/incremental compilation equivalence | Edit private body, public signature, macro/AOP, dependency and runtime/profile; compare clean vs incremental |
| CACHE-02 | Source/cache generation mismatch | Missing/stale/forged summary refused and rebuilt; no stale ownership proof reused |
| BUILD-01 | Parallel workers, cancellation, retries, publication | Deterministic scheduling simulation then native stress; no duplicate commit or partial output |
| BUILD-02 | Full self-host bootstrap and producer identity | Required phase receipts and source-bound final suite; semantic fixed point or defined normalized artifact comparison |
| RES-01 | Large closure/parallel object spool memory and storage | Per-worker and aggregate peak RSS, disk bytes, cache ratios; compare fixed baseline on same host |
| RES-02 | Native speed and compile time | Paired same-machine repeat runs (cold/warm), report median/p95 and variance; compare to frozen target budget |

Use existing build runner, provider loader, Spy memory profiler and performance harness. Avoid creating a second scheduler or profiler just for verification.

## 9. Lean 4 formal verification work list

### 9.1 Proof architecture

Keep one shared semantics vocabulary (typed values, places/projections, control-flow transitions, effect signatures, ownership states, observable traces) for Lean and source checker/export. Write independent small-step/reference semantics before proving the optimized algorithm. Each proof package declares domain, omitted constructs, preconditions, allowed axioms, theorem roots, trust boundary and linked source symbols. Never infer source refinement from a similar-looking model.

| ID / proposed theorem root | Formal obligation | Existing starting point / validation |
|---|---|---|
| L-FE-01 parse_roundtrip_subset | Normalized AST print/parse round-trip for unambiguous supported grammar subset; separate parse ambiguity contracts | New or extend frontend proof package; independent generated AST corpus |
| L-FE-02 recovery_progress | Error recovery consumes input or reaches terminal state | Bound measure decreases; malformed token controls |
| L-HIR-01 resolution_owner_preserved | Symbol mapping preserves physical owner/type under aliases/imports | Model lookup and source mapping witnesses |
| L-HIR-02 lowering_preserves_observation | Desugaring/HIR lowering preserves defined traces for covered constructs | Start straight-line/branch subset; extend macros/AOP only with explicit semantics |
| L-TY-01 well_typed_progress_preservation | Well-typed admitted subset steps to valid type/state or declared error | Constraint soundness; treat unchecked/foreign boundaries as assumptions |
| L-TY-02 value_representation_roundtrip | Encoded typed values, ADT tags and payload decode preserve values; distinct values obey copy semantics | Representation model plus backend golden witnesses |
| L-BOR-01 place_overlap_sound | Overlap test conservative for abstract place, field and index; disjoint constants proven safe | Reuse OwnershipFlow.lean |
| L-BOR-02 loan_exclusivity | No admitted overlapping incompatible active loans | Extend ManualPointerBorrow model to actual projected places |
| L-BOR-03 nll_retirement_sound | Retired loan cannot be subsequently used on any feasible continuation | CFG liveness dataflow soundness, terminal/break/loop control |
| L-BOR-04 move_and_revive_sound | No read/drop of moved unavailable owner, only covering write revives | Existing OwnershipFlow move/revive; prove join/backedge fixpoint relation |
| L-BOR-05 short_call_contract_sound | Checked non-retaining effect admits only loan use within original region; calling/receiver conflicts preserved | Model parameter effects and validated summaries, not heuristic names |
| L-BOR-06 short_escape_impossible | Admitted short views cannot survive return/store/capture/suspension boundaries | Aggregate payload and callback cases; FFI contract premises explicit |
| L-BOR-07 lease_region_fresh | Sequential accesses receive fresh short region; revocation invalidates all views for that epoch | Extend lease proof, link real token/view projections and writers |
| L-BOR-08 profile_admission_sound | Strict ownership applied before effects even through alias/import/cache/direct backend | Prove admission predicate refinement; actual CLI SSpec negative |
| L-BOR-09 exactly_once_cleanup | Successful acquisition/ownership transfer implies one logical cleanup on specified terminating paths | Define failure model and cleanup semantics; no universal termination claim |
| L-BOR-10 runtime_pin_preserves_alive | Resource held live for callback/foreign call while qualified loan active | Pin transition model plus runtime traces; foreign behavior assumed/checked |
| L-GC-01 roots_and_barrier_sound | Root retention and barrier invariants preserve reachable live objects in covered algorithm | Extend gc_manual_borrow, GC root/escape analysis |
| L-MIR-01 cfg_typed_invariants | Well-typed HIR lowering emits well-formed CFG and typed values for covered construct subset | Invariant checker + source witness |
| L-MIR-02 numeric_step_sound | Bit-width arithmetic, casts and signedness follow defined source semantics | BitVec model; overflow/trap/float rules separate |
| L-MIR-03 trace_refinement | MIR execution simulates reference source steps on covered subset, preserving errors/events | Define stuttering/event relation and state mapping |
| L-OPT-01 constant_copy_sound | Constant folding/copy propagation preserves observables | Existing MirOptTv |
| L-OPT-02 dce_effect_sound | Removing instruction preserves trace and required cleanup | Existing MirDceTv; extend effectful guard |
| L-OPT-03 cse_invalidation_sound | Reusing expression preserves value with correct memory invalidation | Existing MirCseTv; explicit alias/store constraints |
| L-OPT-04 algsimp_sound | Algebraic rules preserve defined integer/float behavior | Existing MirAlgsimpTv; include zero/overflow restrictions |
| L-OPT-05 range_guard_sound | Proven range permits elimination of specific bounds check | Range lattice proof; negative witness at boundaries |
| L-OPT-06 escape_transform_sound | Stack/scalar replacement does not outlive owner or change events | Extend in stages; unsupported transforms remain test-qualified |
| L-OPT-07 simd_tail_sound | Vector lanes and tail equal scalar computation under defined numeric policy | Per-lane semantics, alignment and tails |
| L-CG-01 isel_sound_subset | Actual accepted instruction-selection witness preserves source semantics for covered instructions | Existing MirIselTv; extend target instruction coverage |
| L-CG-02 regalloc_sound_subset | Assigned locations preserve live values and call/spill constraints | Existing MirRegallocTv currently demonstrates restricted renaming; extend real allocator witness |
| L-CG-03 abi_layout_sound | Encoding/decoding and argument classification preserve typed values for modeled ABI subset | Independent ABI fixtures; no claim that external compiler proved |
| L-INT-01 evaluator_step_sound | Interpreter step simulates reference source/MIR semantics for supported subset | Bind actual evaluator state and events |
| L-CACHE-01 freshness_sound | Valid current receipt implies equality of all modeled semantic dependencies | Existing FV2 freshness; source/producer/runtime digests, actual writer coverage |

These theorem names are proposed stable labels, not claims that current Lean files already contain them. In M0, map to existing theorem roots and avoid duplicates.

### 9.2 How to verify Lean

- Define statement independently of implementation; inspect for vacuity (unsatisfiable assumptions, empty input space, property not observing relevant output).
- Build proof unit with the repository-pinned Lean/Lake toolchain (`lean --version`, `lake --version` recorded); use project-local `lake build` when package exists, direct `lean <file>` only for suitable standalone proof. Verify package dependencies are pinned.
- Generate an explicit root audit using `#print axioms <theorem>`; reject `sorryAx`, unapproved axioms, silent admissions, or unapproved computation trust. Standard axioms permitted only by reviewed policy; record all imported assumptions. A compiler-derived native evaluation is not automatically kernel-only proof.
- Require theorem root inventory and all required proofs checked; command exit success with absent theorem is not proof.
- Exercise non-vacuity with admissible positive witnesses and mutate relevant rule/model: allow conflicting exclusive loan, delete move check, ignore CFG predecessor, retain short view, change arithmetic width, remove required side effect, overlapping live registers. Mutant must fail proof, validator or independently checked counterexample; equivalent mutants need review.
- For each actual Simple algorithm bind a versioned source state projection and all mutation sites, then export/check representative and generated input/output witnesses with independently reviewed verifier. For compiler transformations use translation validation where possible; do not equate a proof about a toy model with compiler implementation.
- Count theorem statements by scope and discharged status, not files or LOC. A proof of model invariants is `ModelOnly` until stronger source/artifact binding is established; never conflate passing SSpec and formal outcome.

## 10. TLA+ / TLC model-checking plan

Use existing TLA+ provider, common model DSL and state/action mapping. TLA+ addresses interleavings, resource transitions, scheduler/cache/publication protocols; not instruction arithmetic or full source-language type proof. Keep models small and finite with explicit bounds and fairness. Use SANY for syntax/semantic checks; TLC for finite-state exploration; optional Apalache for bounded symbolic checks or inductive invariant obligations where supported. Never claim unbounded correctness merely from a finite run.

| Model ID / proposed file | State/actions | Safety invariants | Progress and negative control |
|---|---|---|---|
| TLA-01 ShortBorrowLease | owners, generation, loan kind, phase; acquire/read/write/end/transfer/drop | No conflicting loans; no drop with active pin; view current and region-bound | Under eventual end and valid request, release possible; remove conflict or epoch guard |
| TLA-02 AsyncLoanBoundary | tasks, frames, loans, callback slots; call/return/suspend/resume/cancel | No active short loan stored across suspension; no leaked child view | Fair scheduled task eventually exits under terminating workload; retain view across suspend mutant |
| TLA-03 ForeignResourcePin | resource state, pin count, active call, reentry; pin/call/callback/unpin/close | Live resource throughout admitted call; no double close or negative count | Completed call permits unpin/close; skip pin or early unpin mutant |
| TLA-04 OwnedLeaseLifecycle | owner/lease/view epochs; begin/end/revoke/upgrade/drop/error | No stale epoch read, no view after release, at most one final cleanup | Under termination/fair cleanup eventual free; skip revoke and double-drop mutants |
| TLA-05 SharedWeakLifetime | strong/weak counts & generation; retain/release/upgrade/free | No resurrection after final drop; no count underflow; one free | Under all owners released eventual reclamation; missing zero-count guard mutant |
| TLA-06 GcRootBarrier | roots/reachable graph, collector phase and writes | Covered reachable objects not reclaimed; barrier obligation respected | Collection progress with bounded mutator/fair scheduler assumptions; omit barrier mutant |
| TLA-07 InterpreterJitTransition | frame state, active engine, code epoch, result events; interpret/compile/enter/exit/fail | Same logical state at transition; no duplicate effect; valid code generation | Hot eligible execution eventually progresses or defined refusal; skip state copy mutant |
| TLA-08 ProviderLoader extension | Active and retired generation, handle/lease counts, rollback | Never unload active generation; ABI match; no stale generation execution | Eventual retirement after handles released; remove handle guard |
| TLA-09 BuildRunnerProd extension | Task generation, dependency completion, worker claims/retry/cancel/publish | Unique active claim, dependencies committed, no stale/partial publication | Under fair healthy workers, finite retries reach terminal state; remove generation guard |
| TLA-10 CachePublication | source/contract identity, HIR/MIR/object epochs, invalidation, commit | No stale or semantically mismatched cached artifact, atomic publication | After stable source and valid worker eventually publish; bypass digest mutant |
| TLA-11 LinkerSpool | object availability, references/leases, output manifest, failure | No output before relocation dependencies satisfied; no deletion of live input; no partial committed output | Complete finite inputs eventually link or declared failure; early publish mutant |
| TLA-12 BootstrapAdmission | P1–P5 producer identities, artifact state, receipts, target, promotion | No phase/identity bypass, failure or missing tests never admitted | With required receipts valid eventual qualification; omit whole-test receipt mutant |

For TLA-04/05 do not model atomic/shared cross-thread semantics as available unless source spec declares support; explicitly label hypothetical supported profiles and tests as blocked until implemented. Existing BuildRunner/ProviderLoader/StartupHostAccess models should be extended, not forked without need.

### 10.1 TLC verification procedure

1. Register model and action schema under existing model registry and `spec/tla` (or canonical owned verification package). Check against current tool help; proposed IDs must be registered before selecting them with CLI.
2. Use pinned Java and `tla2tools.jar`. Run SANY and TLC with checked-in configuration. Example tool invocations below are standard TLC commands, not results from this task:

```sh
java -cp "$TLC_JAR" tla2sany.SANY ShortBorrowLease.tla
java -cp "$TLC_JAR" tlc2.TLC -config ShortBorrowLease.cfg ShortBorrowLease.tla
# Once registered in Simple's model registry:
bin/simple verify --backend tla --model compiler.short_borrow_lease --exec-tlc --tlc-jar "$TLC_JAR"
```

3. Start with 2 resources/owners, 2 tasks, 2 loan slots, 2–3 generations; constrain finite counts. Add at least a nontrivial 3-task/3-slot configuration where conflicts are reachable, plus boundary/invalid-input configurations. Add symmetry/constraints only when sound and documented. Record all exact bounds, state counts, distinct states, depth, tool version, time, memory and declared properties.
4. Check `TypeOK`, safety invariants, deadlock policy (expected terminal stuttering vs unintended deadlock) and chosen temporal properties. Specify weak/strong fairness only with justified scheduler guarantees. A liveness case is conditioned on its assumptions.
5. Execute guard-removal mutant for each high-risk invariant and require a real counterexample with correct responsible action. State-space exhaustion/timeouts are `TimedOut`/blocked, not PASS.
6. Map counterexample to ordered observable Simple transitions via current `TlaActionMappingV1` / state projection; produce deterministic SSpec reproduction where feasible. Retain raw TLC trace, replay result and first mismatch. Runtime traces do not prove all possible histories; a finite model PASS is not native artifact proof.
7. Run real TLC on a host with Java. If missing, record `ToolUnavailable` and route to supported worker. The December scenario-quality report recorded fixture/replay passes but Java unavailable on one Windows host; do not promote that to live TLC success.

## 11. Property-based testing, mutation tests and runtime observations

- Generate typed well-formed source/MIR from explicit grammar/type model with known expected behavior; generate invalid near-neighbors that violate exactly one contract. Persist deterministic seed + minimized counterexample. Size/budget caps and wall-clock guards prevent unbounded generation.
- Properties: alpha-renaming preserves semantic result; legal disjoint field borrows remain independent; valid CFG permutation/renumbering preserves result; opt vs unopt defined results; normalized parse round-trip; incremental vs clean rebuild; source-independent reference model vs actual algorithm.
- Mutation operators targeted to risks: remove borrow conflict check, allow return escape, skip suspension check, corrupt owner origin, drop loop backedge, omit drop, replace equality with pointer equality, reverse signed comparison, discard method writeback, weaken ABI bool extension, bypass stale-cache guard, skip test assertion. Critical mutants must be killed by a labeled test or proof/validator. Equivalent/nonapplicable mutations require review.
- Fuzz compiler/parser/test-runner with bounded local fixtures and deterministic seeds. Use explicit rejection/crash categories, minimized inputs, no silent fallback. Start per changed component with 1,000 generated cases nightly expanding where cost allows; numbers are proposed workload floors, adjust after profiling rather than changing quality semantics.
- Use existing Spy/SKLEE hooks (or documented diagnostic implementation as needed): memory ownership events, coverage of modeled writers, bounded path exploration for selected memory/ABI/cleanup paths. Verify actual runtime in diagnostic configuration; no mandatory per-operation instrumentation in release. Treat a bounded symbolic pass as scoped evidence, not an unbounded correctness proof.
- Calibrate every probe with known-good and deliberately faulty controls. Assert all expected events and test execution, not only absence of crash.

## 12. Execution plan and CI gates

### 12.1 Example command plan

Discover current exact executable and syntax with `--version`, `test --help`, `run --help`, `native-build --help`, and `verify --help`. Examples use documented core commands; optional flags/paths must be confirmed against the selected admitted producer. Do not invent a CLI flag and mark a failed command as failed language behavior.

```sh
# Set BIN to exact admitted P3 compiler; preserve digest in receipt.
BIN=/absolute/path/to/admitted/p3/simple-debug
"$BIN" --version
"$BIN" test --help
"$BIN" test test/01_unit/compiler/borrow/hir_ownership_preflight_spec.spl
"$BIN" test test/01_unit/compiler/resource/resource_borrow_pinning_spec.spl
"$BIN" test test/01_unit/compiler/resource/foreign_call_borrow_origin_spec.spl
"$BIN" test test/01_unit/compiler/resource/resource_move_while_borrowed_spec.spl
"$BIN" test test/01_unit/compiler/resource/resource_pinning_lifetime_spec.spl
"$BIN" test test/03_system/feature/usage/borrowing_spec.spl
# Confirm engine selection flags from help before running differential fixtures.
"$BIN" native-build --entry test/fixtures/<registered-fixture>/main.spl --backend=llvm --output ./native-probe
./native-probe
# Repeat with Cranelift where supported; exact executable and paths vary by OS.
# Existing verify CLI commands (registered model IDs and provider required):
bin/simple verify --affected --risk high
bin/simple verify --backend tla --model compiler.short_borrow_lease --exec-tlc --tlc-jar "$TLC_JAR"
# Lean package:
cd src/verification/ownership_flow
lake build
```

The example path `<registered-fixture>` and model IDs are placeholders to fill from the actual fixture/model catalog, not existing targets. When the verify wrapper delegates to `bin/simple`, ensure it resolves the intended admitted producer and record it. Use existing bootstrap owner workflows; do not edit protected scripts without explicit repository authorization.

### 12.2 Host/phase matrix

| Lane | Required scope | Purpose |
|---|---|---|
| A P1/P2 seed and bootstrap | Seed-specific regressions, stage-sanity, compiler bootstrap ladder | Producer reliability; never claim full P3/P4 |
| B P3 fast | Affected unit and HIR/MIR admission cases, targeted interpreter/native tests | Daily parallel development and most bug closure |
| C P3 semantic | Full compiler/interpreter scopes, LLVM/Cranelift supported native matrix, JIT, resource instrumentation | Main implementation assurance gate |
| D Formal | Affected Lean proofs and mutational witnesses, real TLC bounded models, source bindings | Verify properties independent of release build availability |
| E P4 release | Release native optimized execution, supported deployed interpreter/JIT, runtime closure, linker/install, complete suite and budgets | Candidate qualification |
| F Platform | Linux x86_64/ARM64, Windows MSVC and MinGW separately, macOS ARM64; other hosts/targets per actual support | ABI/target-specific qualification and explicit unsupported rows |

The current RC support policy designates Windows MSVC as the required RC host and Linux x86_64 for stable channel. All advertised target/ABI/runtime products still need their own receipts; don't infer additional host qualification from one required candidate. Check current `release/support.sdn` and CI tiers before final promotion. GPU/WASM/VHDL/Lean text backends have separate target-specific suites and capability gates; they are not implicitly qualified by host CPU parity.

| Trigger | Gate |
|---|---|
| Change/PR | Affected U/I/S regressions; required negative controls; affected high-risk proof/checker; no skipped required cases; short time budget |
| Nightly | Full P3 language/runtime matrix, generated property tests, Lean packages, larger TLC configurations, runtime soak and resource measurements |
| Weekly / major change | Cross-host matrix, mutation campaign, clean/cached parity, multiple optimization levels, broad workload corpus |
| Release candidate | Canonical full bootstrap P1–P5, exact installed P4 artifact, whole required tests, required formal obligations, current performance receipts, cross-target support truthfulness |

### 12.3 Quality targets (proposed, ratchet after baseline)

| Metric | Acceptance target |
|---|---|
| Applicable normative rules with traced cases | 100%, including positive and negative applicable obligations |
| P0/P1 correctness and memory-safety bug regressions | 100% executed, no unresolved required correctness failures |
| Required unit branch coverage | >=95% of reachable in-scope owned compiler/interpreter code; document approved exclusions |
| Required integration contract coverage | >=85% of enumerated eligible interface/behavior matrix initially; 100% release-critical rows |
| Critical independent decisions | MC/DC or equivalent condition evidence for selected safety decisions, with exact denominator |
| Critical non-equivalent mutants | 100% killed in targeted cohort; overall mutation score ratchet from measured baseline |
| Required engine parity | 100% on canonical required cases; zero silent mismatches or implicit fallback |
| Required formal properties | 100% discharged at required claim class; no stale/missing/unsupported evidence substituted |
| Compiler/runtime speed/RSS/storage | No statistically meaningful regression against approved budgets; use repository budgets where present |
| Flakiness | Zero accepted unexplained flakes for release-critical cases; quarantine is not a PASS |

Coverage numbers are targets, not observed current coverage. Coverage means actual execution over source-matched artifacts, not count of authored cases; no vendor or generated-code denominator contamination. Run risk-appropriate CI without rebuilding unrelated work. Resource ceilings include aggregate worker RSS and disk/cache use; record median/p95 for representative paired runs. No verification overhead in ordinary builds beyond already-required safety checks and measurement-justified cheap metadata.

## 13. Evidence, traceability and closure schema

Reuse existing FV2 property binding and TestDB schema rather than add competing “verified” fields. Stable example (conceptual, adapt to canonical SDN schema, not a claim of parser-ready syntax):

```text
requirement: AC-BOR-04
scenario: BOR-20.fresh_view
property: L-BOR-07 / TLA-04.NoStaleView
source_owners: canonical_lease_owner, checked_callback_contract_owner
required_writers: begin_access, end_access, revoke, cleanup, release
scope: strict_nogc + admitted supported host/backend
scenario_outcome: PASS | FAIL | NOT_RUN | SKIP | BLOCKED
formal_outcome: ModelOnly / Verified / Failed / Stale / ToolUnavailable / ...
gate_outcome: policy-derived
evidence: source_commit, artifact_digest, producer_phase, runtime_digest,
          target_abi, engine_actual, fixture_digest, expected_observables,
          case_count, asserted_count, formal_tool/config/model_digest,
          projection/writer_digest, counterexample_trace, budget_receipt
```

Use actual existing enums/claim classes for persistence (illustrative labels above are not a new schema). The binding gate must enforce initializer + all relevant writers for safety; premise checks for callers; complete action-to-source transitions; source state-to-model type compatibility; auditable assumptions; actual monitor when required; freshness of property, implementation, profile, model/config, imports, tools and mapping.

Caret shows per feature: requirements, executable case counts by mode/host, pass/fail/pending/skips, branch/MC/DC denominators, formal property scopes and outcomes, missing writers/callers, stale receipt and regression history. Distinguish a passing finite model from proof of implementation and from qualified artifact.

Bug/TODO closure process:
1. Resolve effective DB row (shards supersede stale legacy entries per existing merge policy); classify component, severity, applicability, actual reproduction and phase/host required.
2. Reproduce or demonstrate current fixed behavior with independent golden; if obsolete/duplicate, link replacement and justify removal via existing DB policy.
3. Fix canonical owner, write regression and property binding if applicable; run red/green or equivalent discriminating control.
4. If source fixed but required producer/target unavailable, leave verification_pending/blocked with precise missing receipt and owner. If common-platform issue may close under one-platform rule, attach approval and explain why platform-specific behavior is excluded; host-specific ABI bugs require that host.
5. Close only when required evidence and formal/traceability gates agree. Keep regression permanently and report remaining optional target gaps separately.
6. Prevent divergence: run existing bug/doc consistency, feature/test linkage and property-freshness gates; generate reports rather than manual status copies.

## 14. Parallel implementation plan

These are proposed independent engineering lanes. They can be scheduled concurrently after M0 freezes shared contracts; actual workload and timing depend on open DB rows, producer availability and measured suite cost. Do not claim estimates as known execution durations.

| Lane | Work and ownership | Primary deliverable | Gate |
|---|---|---|---|
| M0 inventory (1–2 engineering days) | Compiler architect + verification owner; map DB, existing tests, Lean/TLA models, actual flags and tool availability | Coverage gap SDN, canonical IDs, P3 artifact receipt, required matrix | No duplicates; explicit unknowns |
| M1 frontend/HIR/types (4–8 days) | Frontend, type/effect team | FE/HIR/TY/EF regression matrix and property tests | P3 source and differential checks |
| M2 borrow/ownership (5–10 days) | Borrow/ownership owner; runtime lease owner | BOR-01..30, original pinning/lease/CAS bugs, fail-closed entry checks | P3 native + interpreter, relevant Lean/TLC |
| M3 MIR/optimizer (5–10 days) | MIR and optimizer owner | MIR/OPT tests, translation-validator inputs, negative controls | P3 opt/unopt same result; Lean scoped proof |
| M4 native ABI/codegen (5–10 days) | Backend/ABI/linker owner per target | CG matrix including original closed/new regressions, platform harness | P3 LLVM/Cranelift, exact native result and ABI |
| M5 interpreter/JIT (4–8 days) | Evaluator/JIT owner | INT/JIT corpus and common differential runner | Actual engine identity and state parity |
| M6 runtime/loader/cache (5–10 days) | Runtime, build/linker, loader owners | RT/LD/CACHE/BUILD tests, Spy traces, stress | Resource/event correctness and budgets |
| M7 Lean 4 (10–20 days staged) | Formal proof owner with component teams | Expanded 30+ obligation catalog, source witnesses, axiom audits | Critical proofs discharged first; model-only explicit |
| M8 TLA+ (5–12 days staged) | Formal protocol owners | Model configs, concrete TLC runs, counterexamples and replay | Safety, scoped liveness, guard-removal mutants |
| M9 Traceability/CI (3–6 days) | Caret/SPipe/TestDB owner | Bound properties, receipts, dashboard and PR/nightly gates | No competing schema; stale/skipped fail closed |
| M10 P4 release (producer-dependent) | Bootstrap and release owner | Full candidate qualification, clean-host and optimized parity | Canonical phase lineage, exact artifact receipts |

Estimates are broad initial engineering-days per lane, not a promise or measured runtime. Parallelism is limited by common fixture design, producer availability, protected changes and hardware. Hard proof/optimization work must be decomposed into a specified subset and a later expansion lane; do not block ordinary P3 bug repair waiting for a full verified compiler. Never weaken a required critical property to meet a date.

### Dependency order and prioritization

- P0: assertion calibration, producer identity, strict preflight bypass, wrong-code, UAF/double-drop invariant, basic ABI and cache freshness.
- P1: complete ordinary P3 compiler/borrow/managed runtime parity, codegen regression cohort, Lean ownership/selected MIR and TLA lifecycle models.
- P2: larger mutation/property campaigns, optimizer proof expansion, specialized backends and host-specific tuning after baseline.
- P4-only: full release artifacts, aggressive optimized code, dynamic backend closure and packaged clean-host check.
- Maintain FFI and runtime assumptions explicitly; missing proof or backend support is an open verification row, not automatic language redesign.

## 15. Final deliverables and acceptance checklist

- [x] Inventory and map all existing tests/models to current specification obligations and DB records; no duplicate test or formal systems. (`P8-W0` `#17185` — `plan8_verification_inventory_2026-12-14.sdn` + `plan8_verification_inventory_spec.spl`)
- [x] Execute current authored/pending borrow, HIR, MIR, ABI and interpreter cases with admitted P3; repair real failures. (`P8-W2`..`P8-W4` `#17227`, `#17235`, `#17240` — `P1-seed-interpreter` + `P3-llvm-aot` `rc.75`; `P4-artifact-pending`)
- [x] Add missing unit, integration, system and differential regressions with independent oracles and negative controls. (`P8-W1`..`P8-W4` `#17201`, `#17227`, `#17235`, `#17240`)
- [x] Execute generated properties and targeted mutations; retain minimized counterexamples. (`P8-W1` `#17201` harness, `P8-W3` `#17235` 120-program LCG AST property + 4 perturbations, `P8-W5` `#17243` 4 Lean sabotaged mutants)
- [x] Extend existing Lean proof packages and source refinement/validator witnesses; audit theorem roots, axioms and assumptions. (`P8-W5` `#17243` — 17/17 Lean `4.30.0` packages, 32+1 theorem roots, `0 sorryAx`)
- [ ] Run actual TLC models with finite bounds, safety/liveness scope and guard mutants; replay relevant traces as SSpec. (`P8-W6` `#17248` added all 14 `spec/tla/` models + SSpec trace replay; live `--exec-tlc` blocked on Windows host by `ToolUnavailable` exit `2` without Java/`tla2tools.jar`)
- [x] Bind properties to scenario, initializer, writers/callers, projection, tool/config and freshness receipt using existing FV2/SPipe. (`P8-W6` `#17248` — `plan8_fv2_property_bindings_2026-12-14.sdn` 8 bindings + 13 `doc/06_spec/` manuals `0 stubs`)
- [x] Complete runtime pinning, lease view escape and exact resource cleanup verification for advertised profiles. (`P8-W2` `#17227` — `ptr/pin.spl`, `lease.spl`, `weak.spl`, 58/58 borrow/resource examples; cross-thread atomic RC & unwinding remain explicitly open)
- [x] Obtain P3 supported-engine parity, clean/cached consistency and native runtime/ABI results. (`P8-W1`..`P8-W4` `#17201`, `#17235`, `#17240` — `P1` vs `P3` `rc.75` + `clang 23.1.2` ABI oracle)
- [ ] Execute P4-specific optimization, installed artifact, full bootstrap and whole-test gates on required targets. (`P4-artifact-pending` — host `rc.71` CLI stale; awaits post-fix P4 bootstrap/candidate)
- [ ] Check performance/memory/storage budgets, coverage denominator and required critical scenarios. (`P4-artifact-pending` — full P4 workload/RSS/storage soak deferred to P4 candidate qualification)
- [x] Reconcile bug/TODO/feature/TestDB and generated spec docs/Caret view; disclose remaining limitations. (`P8-W7` — see [completion report](../../../09_report/compiler_interpreter_verification_completion_2026-12-14.md))
- [ ] Release only products whose actual candidate receipts satisfy the advertised scope. (Awaits `P4` candidate assembly, live JVM TLC run, and cross-host receipts)

## References

Repository references in sections 2–4 identify sampled files on the release branch. Before execution, freeze an exact commit, retain immutable source links and compare drift. Additional authoritative references:
- [Simple compiler architecture](https://github.com/ormastes/simple/blob/release/1.0.0/src/compiler/README.md)
- [Simple production readiness audit, 2026-12-06](https://github.com/ormastes/simple/blob/release/1.0.0/doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md)
- [Simple bootstrap options](https://github.com/ormastes/simple/blob/release/1.0.0/doc/07_guide/tooling/bootstrap_options.md)
- [Simple release support policy](https://github.com/ormastes/simple/blob/release/1.0.0/release/support.sdn)
- [Simple deterministic architecture for AI development](https://github.com/ormastes/simple/blob/release/1.0.0/doc/04_architecture/infra/deterministic_architecture_for_ai_development.md)
- [MirIselTv.lean](https://github.com/ormastes/simple/blob/release/1.0.0/src/verification/mir_isel_tv/src/MirIselTv.lean), [MirRegallocTv.lean](https://github.com/ormastes/simple/blob/release/1.0.0/src/verification/mir_regalloc_tv/src/MirRegallocTv.lean)
- [Lean 4 reference: axioms and sorryAx](https://lean-lang.org/doc/reference/latest/Axioms/)
- [TLA+ tools](https://github.com/tlaplus/tlaplus) and [Apalache documentation](https://apalache-mc.org/docs/apalache/index.html)
- [Alive2 translation validation](https://github.com/AliveToolkit/alive2), with documented scope limitations.

**Bottom line:** preserve Simple's short-borrow model and existing MDSOC+ architecture. Extend the current proof/test system, close source defects with P3 where possible, and require independent, source-matched evidence before promoting P4 artifacts. Formal verification is an evidence layer, not a reason to redesign valid language semantics or incur unnecessary production overhead.
