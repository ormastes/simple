# SKLEE Strict_v1 Profile, Scalar `bucket_boundary` Oracle & Engine Hygiene

- **Source Spec:** [sklee_scalar_and_profile_spec.spl](../../../../test/01_unit/lib/trace/sklee_scalar_and_profile_spec.spl)
- **Source Hash (SHA-256):** `5eb6429edb40345b94414c16ea901ef88d62a077753e295f0fd853337edebac9`
- **Status:** Active

## Purpose & Audience

Documents strict `simple.spy/sklee-v1` SDN profile validation, `@sklee` selection precedence, scalar `bucket_boundary` symbolic solving (`0x09 -> 11` vs `ret <= 11` zero-finding), `QF_BV` SMT-LIB2 query generation, exhaustive 256-value `u8` and 8/16/32/64-bit integer semantics, contract/budget/COW state isolation, hash-consed AST collision guards, and worker-pinned query cache hygiene for Spy and compiler engineers.

## Scope & Preconditions

- Modules covered: `src/lib/common/trace/sklee_profile_strict_v1.spl`, `src/lib/common/trace/sklee_engine_v1.spl`.
- Preconditions: pure `std-diagnostics` execution with zero dynamic provider or solver loading during configuration parsing (`provider_load_count == 0`).

## Primary Workflow

1. Parse `simple.spy/sklee-v1` via `sklee_profile_parse_strict_v1`, enforcing sole `sklee:` root, exact 12-key schema, canonical base-10 bounds (`-0` and leading zeros rejected), exact `U8..I64` range checks, `max_query_ms <= max_run_ms`, and disjoint `replay_required` / `replay_optional` arrays containing `mir`.
2. Resolve effective profile selection via `sklee_resolve_profile_selection_v1`, letting explicit profile names override `@sklee` tag defaults while rejecting conflicting equal-priority tags with `SKLEE-PROFILE-E-CONFLICTING-POLICY`.
3. Execute `sklee_analyze_bucket_boundary_v1` over `bucket_boundary(x)` (`x in 0..9`), emitting the `QF_BV` SMT-LIB2 script and sealed `SKLW` witness `0x09 -> 11` (`post.ret_le_10`) with `runtime_epoch_opt = nil`, and verifying zero findings under `post.ret_le_11`.
4. Validate contract boundaries (`EmptyDomain`, `IncompleteHiddenObligation`, `SKLEE-E-TEST-HELPER-IN-APP`), independent loop/recursion/memory/live-state limits, COW sibling memory isolation, forced hash-collision AST checks (`SkleeExprArenaV1`), and `(worker_id, query_id)` query cache pinning.

## Scenarios

- Step 1: Parse `bucket-small` and full-width `U64`/`I64` profiles with `provider_load_count == 0`, reject `schema: 2`, `-0`, reversed/overflowed bounds, `max_query_ms > max_run_ms`, overlapping replay arrays, and conflicting `@sklee` tags.
- Step 2: Analyze `bucket_boundary` for `post.ret_le_10` (2 arms, 0 pending, 10 inputs checked, witness byte `0x09 -> 11`) and `post.ret_le_11` (0 findings, 10 inputs checked), emit `QF_BV` SMT2, and run 256-input `u8` + `8/16/32/64`-bit arithmetic checks.
- Step 3: Exercise `EmptyDomain`, `admit` hidden-obligation blocking, test-helper rejection, loop/recursion/memory/live-state limits, simultaneous finding + timeout, COW sibling independence, forced hash-collision non-merging, common constraint prefix depth, and stale/invalid-model query cache rejection.

## Verification & Expected Outcomes

Valid profiles yield deterministic `fnv1a_hash64_text_v1` digests with zero provider loads; `bucket_boundary` produces the unique `0x09 -> 11` candidate witness for `ret <= 10` and `NoneObserved` for `ret <= 11`; forced hash collisions never merge distinct expressions; stale worker replies and invalid SAT models are quarantined before caching.

## Evidence & Provenance

```text
ext=simple.spy/sklee-v1|loads=0|wide=true|conf=SKLEE-PROFILE-E-CONFLICTING-POLICY
arms=2|x=9|ret=11|pass_cnt=0
col_avoid=1|prefix=2|stale=1|quar=1
```

## Requirements Traceability

- `REQ-SKL-001` · `REQ-SKL-002` · `REQ-SKL-003` · `REQ-SKL-005`

## Unsupported Modes & Limitations

- Profile parsing never initializes `z3` or loads `simple_spy_analysis_plugin_v1`; floating-point and physical addresses remain outside `simple.spy/sklee-v1` scalar qualification.

## Troubleshooting & Recovery

- On `SKLEE-PROFILE-E-BOUNDS-FORMAT`, `SKLEE-PROFILE-E-BOUNDS-REVERSED`, or `SKLEE-PROFILE-E-BOUNDS-OVERFLOW`, ensure bounds are canonical base-10 strings within the declared `SkleeIntTypeKindV1` range and `lo <= hi`.
- On `SKLEE-PROFILE-E-CONFLICTING-POLICY`, pass an explicit profile selection to disambiguate multiple `@sklee` tags.

## Generation History

- Generated and verified against SHA-256 `5eb6429edb40345b94414c16ea901ef88d62a077753e295f0fd853337edebac9` on 2026-12-11.
