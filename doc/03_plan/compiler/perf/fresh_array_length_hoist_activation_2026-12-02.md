# Fresh local checked-array length hoist: runtime-owner activation

The collection optimizer now has a narrow MIR transform for a freshly allocated dynamic [u8] local. The optimization moves only the existing first mandatory header length call, unchanged, to the sole entry block after every existing entry instruction. The original checked indexed-read call remains. No new runtime call, unchecked primitive, ABI, or allocation layout is introduced.

## Proof

- Exact graph: entry → header → body → header, header → returning exit; four distinct block IDs and actual entry identity. Entry always executes the first length query even if the loop body has zero trips.
- The query must be the first header instruction. Its runtime-origin callee has the corresponding nonvariadic ABI; length result is separate from the receiver.
- The receiver must be a non-argument, non-borrowed dynamic [u8] local. An admitted runtime-origin rt_array_new establishes the fresh owner. Entry accepts scalar operations and admitted rt_array_push on that exact receiver with scalar element operands. Any alias assignment, unknown call, pointer extraction, owner rewrite or escape rejects the proof.
- Other header and body operations are integer/bool scalar operations or the exact checked rt_bytes_u8_at runtime call on the same receiver with a scalar index. No writes to the receiver or length; no callbacks, unchecked reads, pointer operations or escaping effects. Exit is scalar-only.
- No borrowed parameter is admitted until actual immutable ownership/lifetime and concurrency guarantees are carried by the relevant pipeline.

## Runtime authority and activation boundary

CollectionOptimization already requires caller admission for runtime-read identities. Fresh-owner authorization is separate because construction and append are not pure reads. A trusted caller must prove the chosen runtime implementation/ABI and fresh-owner guarantees for all four exact symbols: rt_array_new, rt_array_push, rt_array_len, rt_bytes_u8_at. Missing or partial admission clears the authorization. The production pass invokes the proven transform only under this authorization.

Current general MIR pass dispatch in src/compiler/60.mir_opt/mir_opt/mod.spl creates a fresh CollectionOptimization for both typed and serial dispatch paths without supplying even the existing read admission. optimize_module_for_backend and optimize_mir_module_scoped_v1 are given a backend name but not the actual selected runtime provider identity. TargetOptContext carries CPU capabilities, not runtime ownership authority. A backend name or same-spelling symbol is not proof of the eventual linked runtime. Therefore no default production provider admission is manufactured.

Retain TODO for the actual hosted runtime/ABI authority to flow from admitted native runtime selection into both optimizer dispatch paths. Until then, this transform is intentionally fail-closed in ordinary builds. An admitted current-source artifact must measure emitted length calls and checked getters, semantic controls including alias growth and OOB, and performance before any release speed claim. This change does not adopt or modify the other session's dirty LLVM backend candidate.

## Evidence

Modern SSpec collection_fresh_array_loop_spec.spl drives the real optimizer with explicit admission, positive/zero-trip/sentinel and negative ownership/effect/ABI controls. Retained provisional Linux P1 LLVM producer compiled the exact production proof helper with minimal MIR fixture types and actual runtime; 25 structural controls (three positive transforms with four assertions each, twelve rejection cases, absent authority) passed. This is component proof, not integrated pass qualification or actual compiled loop execution evidence. Current-source SSpec and native codegen/startup measurement remain deferred until the admitted compiler is available. Evidence: C:/dev/wt-perf/remaining-fresh-array-hoist-component.txt and reproducible local driver C:/dev/wt-perf/remaining-fresh-array-hoist-component.py.

## Link owner handoff after PR 13799

The receiver requires a qualified defining-object SHA-256 and a final, unique binding for each of the four operations. The managed runtime snapshot pins archive content. The native linker still accepts separate input objects and selects a link engine after MIR optimization. Grouped native compilation can publish reusable objects before final linking. These paths cannot establish final bindings at optimization time.

A supported production lane needs three owners:

1. The native link planner identifies a sealed static executable lane and qualifies the defining object against the four-operation runtime ABI. It binds the ordered inputs, archive member selection, linker identity and resolution options to the plan. Overrideable symbols and object-only output decline admission.
2. The native compile driver carries the plan digest into the module and object cache keys for both optimizer dispatch paths. Objects compiled under that plan stay private until validation. Cache hits must carry the identical plan digest.
3. The final linker verifies the actual selected defining objects and non-interposable symbol bindings for all four operations before publishing the executable. Missing, duplicate, substituted or stale evidence discards the provisional output. A retry uses ordinary checked compilation with its own cache key.

A production qualification needs positive final-link evidence, substitution and cache-replay rejection controls, and executable bounds/sentinel checks. Pending that evidence, ordinary compilation retains the checked path.
