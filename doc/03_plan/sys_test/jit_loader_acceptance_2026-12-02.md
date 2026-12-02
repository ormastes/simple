# JIT and loader acceptance plan

Date: 2026-12-02, Asia/Seoul. Target: `release/1.0.0`.
Authoring baseline: `1e95d2b507077effd9839857aae08a75db62a6f9`.
Requirements: the user-selected [combined design](../../04_architecture/compiler/optimization/simple_jit_loader_shared_linker_optimization_2026-12-01.md).

This package supplies executable component acceptance and CLI guardrails for
the landed source, plus canonical TODO registrations for missing product
acceptance. It does not replace native execution or performance evidence with
source inspection, routing labels, generated examples or synthetic timings.

## Ownership and shared fixtures

Nine parallel lanes authored execution, policy, loader, linking, observation,
qualification, tracking, manuals and independent Astra review. Root owns the
shared fixture, integration and merge. Other sidecar models: N/A.

`test.helpers.jit_loader_acceptance_v1` returns the actual child stdout,
stderr and signed terminal status through the existing execution-intent
fixture. Only its explicit unavailable sentinel becomes an infrastructure
error; crashes remain failures with their original status. Its SDN reader
only reads/parses a file and never authenticates an issuer or native entry.
CLI-flow cases require `SIMPLE_ACCEPTANCE_CLI` to select a separately admitted,
stable local CLI image, distinct from the compiled SSpec process. No-follow
ancestry and final-path identity checks prevent accidental self-launch; child
`SIMPLE_BINARY` and `SIMPLE_BIN` are pinned to that selection. The helper does
not admit its provenance. Windows captured-environment cases require the
native test producer/provider; an interpreter-only source run is insufficient.
Setup failures call `fail(reason)` and immediately return from the scenario;
recording a failed expectation is not an abort before a native pointer read.

| Specification | Authored scenarios | Principal boundary |
|---|---:|---|
| execution_spec.spl | 6 | Real child CLI, marker reachability, explicit refusals and language checksums |
| profile_admission_spec.spl | 9 | Real profile, shared-policy and manager decisions; observations are not proof |
| loader_spec.spl | 10 | Production SMF writer/mapper/cache; exact ownership before native memory access |
| runtime_link_spec.spl | 20 | Public private-image relocation API with independent fixed byte oracles |
| observation_spec.spl | 9 | Production emitter, drain, codec, fold and Spy/report paths |
| qualification_spec.spl | 12 | Production comparison and qualification predicates; explicitly contract-only inputs |

These are **66 authored scenarios**, not executed/pass counts. Native loader
fixtures require the compiled process ISA and hosted OS before mapping or
calling x86-64 bytes. Unknown/unsupported hosts fail setup rather than silently
passing. Synthetic comparison cohorts test arithmetic only; observed wrapper
receipts establish routing only. No controlled provider-absence injector or
trusted native-entry witness is invented by the tests.

## Requirement traceability and remaining product gates

| Requirement | Component acceptance | Still required for full acceptance |
|---|---|---|
| REQ-01 | execution | Whole-scope native entries bound to published ranges; actual no-provider control (TODO742) |
| REQ-02 | qualification | Pinned Bun cohorts, equivalent outputs and retained actual-native evidence (TODO745) |
| REQ-03 | qualification | Matched HotSpot/default/archive/cache milestones and preparation cost (TODO745) |
| REQ-04 | profile admission, observation | Real native/loader/offline consumers sharing the admitted optimization path (TODO742/745) |
| REQ-05 | runtime link | Demanded symbol/module closure and actual shared runtime publication (TODO742/743) |
| REQ-06 | runtime link, qualification | Native ABI execution per exact 32/64-bit tuple (TODO746) |
| REQ-07 | qualification | Authenticated per-target execution and capability receipts (TODO746) |
| REQ-08 | loader | Concurrent acquisition, active frames, callbacks and retirement (TODO743) |
| REQ-09 | profile admission | Compiler-issued analysis evidence and valid guarded exits (TODO745; existing implementation owners retained) |
| REQ-10 | loader | Persistent native reuse with zero frontend/codegen and exact invalidation (TODO744) |
| REQ-11 | loader, observation | Paired overhead/RSS measurements and bounded retired-code bytes (TODO740/745) |
| REQ-12 | qualification | Actual Phase 3/4 closure/size/provider startup evidence (TODO746) |
| REQ-13 | observation | Target/interrupt no-allocation, deadlines and real constrained execution (TODO746) |
| REQ-14 | execution | Native/interpreter/loaded-artifact semantic parity on qualified producers (TODO742) |

The curated [backlog](../../08_tracking/todo/jit_loader_acceptance_2026-12-02.md)
and canonical `todo_db.sdn` keep these obligations open. Contract-only happy
paths do not close native, composition or performance requirements.

## Verification and manuals

Run each changed acceptance file with the admitted self-hosted runner, retain
actual scenario/assertion counts, binary/source identity and failures, and
collect independently runnable files after an individual failure. Do not
rerun passing criteria unchanged. Native cases use the existing native test
workflow; source discovery is not a binary-owned test listing.

Generate manuals with `simple spipe-docgen <spec> --output doc/06_spec --no-index`
and review their primary steps and folded detail. The bounded canonical RC71
smoke reached a 2,110-file closure and was stopped at the 180-second budget
without a manual. Generator completion and zero-stub status are therefore
unknown. Authored companions must say AUTHORED_MANUAL/AUTHORED_UNRUN, cite
their exact source hash, and must not claim generated or executed proof.

The earlier six-attempt native-build cap remains exhausted. This test/tracking
change does not request another bootstrap attempt or publish a release binary.
Estimated authoring/review/landing effort is 1-3 hours when tooling is usable;
runtime repair and full performance/platform execution have separate effort.
