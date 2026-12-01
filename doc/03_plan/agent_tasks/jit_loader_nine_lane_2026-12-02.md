# JIT and loader: nine-lane continuation

Date: 2026-12-02, Asia/Seoul. Target: `release/1.0.0`.
Integration baseline: `12c4576dea8a47c3d1675e5d2bc4f9764d57f4ad`.
Scope is the user-selected combined JIT/loader/shared-linker plan, including CPU/OS qualification. This continuation does not reduce that scope or claim completion.

| Lane | Owner | Exclusive scope | First review gate |
|---|---|---|---|
| 1 | astra_review | Strict routing, execution-intent helpers, canonical environment removal and route/ABI specs | Preserve upstream getter fix; genuine child environment and source-aligned routing |
| 2 | runner_readiness | Inventory membership query, pure response helpers, batching fixtures | One consistent index observation; fail-closed capture; exclusive setup and early returns |
| 3 | rc73_static_diagnosis | RC73 provenance diagnosis and compiler falsification fixtures | No speculative decoder patch; exact producer and actual execution remain required |
| 4 | profile_admission | sprof bridge and tiered manager admission | Advisory profiles never issue typed-MIR/deoptimization proof; baseline compilation stays distinct |
| 5 | observer_fold | Profile fold and Spy consumer | Exact module/generation/function identity, loss boundaries, bounded state and honest clock units |
| 6 | loader_lifetime | Mapper/module/pin/sweeper lifetime | Exact mapping ownership; no age-only free or unproven drain; cleanup of unpublished candidates |
| 7 | runtime_link | Neutral runtime-image contracts and relocation facade | Reuse existing encoders; target/width checks; transactional private output |
| 8 | native_cache | Provider invalidation and service/semantic cache boundaries | Preserve unrelated cache entries; no fake compiler-free or native-cache claim |
| 9 | target_matrix | Execution qualification validator and SDN target matrix | Distinguish declared/emitted/linked/executed/tier/performance evidence |

Root is integration/merge owner. Astra provides strongest compiler/architecture review; root separately reviews Astra-owned changes. Other sidecar models: N/A. No lane may commit, push or merge another lane's files.

Shared boundaries: frozen V1 wire/link layouts are preserved. Lane 7's neutral `RuntimeLinkTargetV1` does not import compiler, MIR, app or loader implementation. Lane 9's compiler-side projection consumes existing `MirTargetContext` and capability attestations, and is not an execution-evidence issuer. Lane 6 cannot treat a newly declared publication record as a real lease. Profiles are observations, never compiler-issued proof.

Use real assertions and existing SPipe helpers; no pass placeholders or substitute native witnesses. New scenario-specific setup/checker helpers belong to the owning lane and must return before effects on failure. Generated manuals require the admitted generator and review; authored fixtures alone are not executed specifications.

The six-attempt native-build budget remains exhausted. Parallelism does not extend it. No new native build, rebuild workflow dispatch or bootstrap attempt is authorized by this continuation. Read-only source/provenance inspection and bounded source diagnostics continue with immutable runtime identities and preserved caches. Previously passing checks are not repeated unchanged. At most six verification/fix cycles per feature; stop earlier on unchanged failures.

Root schedules independent source checks with separate result paths and retains actual counts, failures and incomplete rows. Native ABI, publication, exact-source CLI, performance, full CPU/OS and formal release qualification remain separate gates. No broad completion or speed claim follows from source diagnostics.
