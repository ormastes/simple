# E4 Multi-Engine Cache-Identity & Cached-SMF Admission Parity

> Verifies closure of flip-readiness gate **G3** (E4 multi-engine cache-identity and cached-SMF admission parity): 1. `compile_options_hash_compute` binds the optional `api_publication_policy` component into its canonical SHA-256 hash so policy flips across `warn_only`, `deny`, and `off` produce distinct cache keys and fail closed as `CACHE_STALE` while preserving backward compatibility for the default unconfigured baseline (`moderate` + unset flag). 2. `driver_types.spl` passes `extreme_public_api_effective_profile_summary_v1()` through `compute_options_hash`, and both `driver_api_interpret.spl` (cached SMF) and `driver_orchestration.spl` (native no-op) consult `extreme_public_api_denies_cached_admission_v1()` to refuse cached admission whenever `SIMPLE_EXTREME_PUBLIC_API=1` and `SIMPLE_SAFETY_PROFILE=robust`. 3. Fresh `decide_api_publication_v1` denies a violating bare-builtin public API symbol at `robust`, matching cached-admission refusal, while allowing `warn_only` and `off` runs.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# E4 Multi-Engine Cache-Identity & Cached-SMF Admission Parity

Verifies closure of flip-readiness gate **G3** (E4 multi-engine cache-identity and cached-SMF admission parity): 1. `compile_options_hash_compute` binds the optional `api_publication_policy` component into its canonical SHA-256 hash so policy flips across `warn_only`, `deny`, and `off` produce distinct cache keys and fail closed as `CACHE_STALE` while preserving backward compatibility for the default unconfigured baseline (`moderate` + unset flag). 2. `driver_types.spl` passes `extreme_public_api_effective_profile_summary_v1()` through `compute_options_hash`, and both `driver_api_interpret.spl` (cached SMF) and `driver_orchestration.spl` (native no-op) consult `extreme_public_api_denies_cached_admission_v1()` to refuse cached admission whenever `SIMPLE_EXTREME_PUBLIC_API=1` and `SIMPLE_SAFETY_PROFILE=robust`. 3. Fresh `decide_api_publication_v1` denies a violating bare-builtin public API symbol at `robust`, matching cached-admission refusal, while allowing `warn_only` and `off` runs.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-007 |
| Category | Compiler |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/compiler/e4_cache_identity_api_guard_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies closure of flip-readiness gate **G3** (E4 multi-engine cache-identity
and cached-SMF admission parity):
1. `compile_options_hash_compute` binds the optional `api_publication_policy`
   component into its canonical SHA-256 hash so policy flips across
   `warn_only`, `deny`, and `off` produce distinct cache keys and fail closed
   as `CACHE_STALE` while preserving backward compatibility for the default
   unconfigured baseline (`moderate` + unset flag).
2. `driver_types.spl` passes `extreme_public_api_effective_profile_summary_v1()`
   through `compute_options_hash`, and both `driver_api_interpret.spl` (cached
   SMF) and `driver_orchestration.spl` (native no-op) consult
   `extreme_public_api_denies_cached_admission_v1()` to refuse cached admission
   whenever `SIMPLE_EXTREME_PUBLIC_API=1` and `SIMPLE_SAFETY_PROFILE=robust`.
3. Fresh `decide_api_publication_v1` denies a violating bare-builtin public API
   symbol at `robust`, matching cached-admission refusal, while allowing
   `warn_only` and `off` runs.

## Syntax
```simple
use compiler.driver.cache.compile_options_hash.{
    compile_options_hash_compute,
    compile_options_hash_validate
}
use compiler.common.api_publication_activation_v1.{
    extreme_public_api_denies_cached_admission_v1,
    extreme_public_api_effective_profile_summary_v1
}
use compiler.common.api_publication_decision_v1.{
    ApiPublicationDispositionV1,
    decide_api_publication_v1
}
use std.nogc_sync_mut.io.process_ops.{process_run}
use app.io.mod.{env_get}
```

## Operator workflow
```bash
SIMPLE_LIB=src SIMPLE_BINARY=bin/local/simple bin/local/simple test test/03_system/compiler/e4_cache_identity_api_guard_spec.spl
```

## Compatibility and limitations
Spawns isolated child processes via `env` and
`std.nogc_sync_mut.io.process_ops.process_run` to verify `SIMPLE_EXTREME_PUBLIC_API`
and `SIMPLE_SAFETY_PROFILE` policy flips without mutating the parent runner's
environment.

## Scenarios

### E4 multi-engine cache-identity and cached-SMF admission parity

#### compile_options_hash_compute api_publication_policy binding

#### produces distinct hashes across warn_only, deny, and off policy flips and rejects stale reuse

- Compute hashes with api_publication_policy set to warn_only, deny, off, and empty default
   - Expected: h_warn_only.hash == h_deny.hash is false
   - Expected: h_warn_only.hash == h_off.hash is false
   - Expected: h_deny.hash == h_off.hash is false
   - Expected: h_default.hash == h_deny.hash is false
- Validate cross-policy reuse as CACHE_STALE and matching policy as CACHE_FRESH
   - Expected: compile_options_hash_validate(h_warn_only, h_deny).status equals `CACHE_STALE`
   - Expected: compile_options_hash_validate(h_off, h_deny).status equals `CACHE_STALE`
   - Expected: compile_options_hash_validate(h_deny, h_warn_only).status equals `CACHE_STALE`
   - Expected: compile_options_hash_validate(h_deny, compute_hash_for_policy("deny")).status equals `CACHE_FRESH`
- Verify full effective-profile summary strings separate robust warn_only, deny, and off while preserving default baseline
   - Expected: hs_default.hash equals `h_default.hash`
   - Expected: hs_warn.hash == hs_deny.hash is false
   - Expected: hs_warn.hash == hs_off.hash is false
   - Expected: hs_deny.hash == hs_off.hash is false
   - Expected: hs_default.hash == hs_deny.hash is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compute hashes with api_publication_policy set to warn_only, deny, off, and empty default")
val h_default = compile_options_hash_compute("llvm", 2, true, false, false, "prod", ["common"])
val h_warn_only = compute_hash_for_policy("warn_only")
val h_deny = compute_hash_for_policy("deny")
val h_off = compute_hash_for_policy("off")

expect(h_warn_only.hash == h_deny.hash).to_equal(false)
expect(h_warn_only.hash == h_off.hash).to_equal(false)
expect(h_deny.hash == h_off.hash).to_equal(false)
expect(h_default.hash == h_deny.hash).to_equal(false)

step("Validate cross-policy reuse as CACHE_STALE and matching policy as CACHE_FRESH")
expect(compile_options_hash_validate(h_warn_only, h_deny).status).to_equal(CACHE_STALE)
expect(compile_options_hash_validate(h_off, h_deny).status).to_equal(CACHE_STALE)
expect(compile_options_hash_validate(h_deny, h_warn_only).status).to_equal(CACHE_STALE)
expect(compile_options_hash_validate(h_deny, compute_hash_for_policy("deny")).status).to_equal(CACHE_FRESH)

step("Verify full effective-profile summary strings separate robust warn_only, deny, and off while preserving default baseline")
val summary_default = "profile=moderate flag=unset disposition=warn_only denies_cached_admission=false"
val summary_robust_warn = "profile=robust flag=unset disposition=warn_only denies_cached_admission=false"
val summary_robust_deny = "profile=robust flag=1 disposition=deny denies_cached_admission=true"
val summary_robust_off = "profile=robust flag=0 disposition=off denies_cached_admission=false"

val hs_default = compute_hash_for_policy(summary_default)
val hs_warn = compute_hash_for_policy(summary_robust_warn)
val hs_deny = compute_hash_for_policy(summary_robust_deny)
val hs_off = compute_hash_for_policy(summary_robust_off)

expect(hs_default.hash).to_equal(h_default.hash)
expect(hs_warn.hash == hs_deny.hash).to_equal(false)
expect(hs_warn.hash == hs_off.hash).to_equal(false)
expect(hs_deny.hash == hs_off.hash).to_equal(false)
expect(hs_default.hash == hs_deny.hash).to_equal(false)
```

</details>

#### subprocess-isolated policy flips and cached-admission refusal parity

#### produces distinct runtime hashes across robust warn_only, deny, and off and refuses cached admission only under deny

- Run isolated probe at robust with SIMPLE_EXTREME_PUBLIC_API unset (warn_only)
   - Expected: code_warn equals `0`
- Run isolated probe at robust with SIMPLE_EXTREME_PUBLIC_API=1 (deny)
   - Expected: code_deny equals `0`
- Run isolated probe at robust with SIMPLE_EXTREME_PUBLIC_API=0 (off)
   - Expected: code_off equals `0`
- Verify all three subprocess hashes are non-empty and pairwise distinct
   - Expected: hash_warn == "" is false
   - Expected: hash_deny == "" is false
   - Expected: hash_off == "" is false
   - Expected: hash_warn == hash_deny is false
   - Expected: hash_warn == hash_off is false
   - Expected: hash_deny == hash_off is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run isolated probe at robust with SIMPLE_EXTREME_PUBLIC_API unset (warn_only)")
val (out_warn, code_warn) = run_e4_policy_probe("unset", "robust")
expect(code_warn).to_equal(0)
expect(out_warn).to_contain("denies_cached_admission=false")
expect(out_warn).to_contain("summary=profile=robust flag=unset disposition=warn_only denies_cached_admission=false")
val hash_warn = extract_field_value(out_warn, "options_hash=")

step("Run isolated probe at robust with SIMPLE_EXTREME_PUBLIC_API=1 (deny)")
val (out_deny, code_deny) = run_e4_policy_probe("1", "robust")
expect(code_deny).to_equal(0)
expect(out_deny).to_contain("denies_cached_admission=true")
expect(out_deny).to_contain("summary=profile=robust flag=1 disposition=deny denies_cached_admission=true")
val hash_deny = extract_field_value(out_deny, "options_hash=")

step("Run isolated probe at robust with SIMPLE_EXTREME_PUBLIC_API=0 (off)")
val (out_off, code_off) = run_e4_policy_probe("0", "robust")
expect(code_off).to_equal(0)
expect(out_off).to_contain("denies_cached_admission=false")
expect(out_off).to_contain("summary=profile=robust flag=0 disposition=off denies_cached_admission=false")
val hash_off = extract_field_value(out_off, "options_hash=")

step("Verify all three subprocess hashes are non-empty and pairwise distinct")
expect(hash_warn == "").to_equal(false)
expect(hash_deny == "").to_equal(false)
expect(hash_off == "").to_equal(false)
expect(hash_warn == hash_deny).to_equal(false)
expect(hash_warn == hash_off).to_equal(false)
expect(hash_deny == hash_off).to_equal(false)
```

</details>

#### wires policy-bound hash identity in driver_types and cached-admission refusal in driver_api_interpret and driver_orchestration

- Confirm driver_types.spl binds extreme_public_api_effective_profile_summary_v1 into compute_options_hash
- Confirm cached SMF admission in driver_api_interpret.spl consults extreme_public_api_denies_cached_admission_v1
- Confirm native no-op admission in driver_orchestration.spl consults extreme_public_api_denies_cached_admission_v1


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Confirm driver_types.spl binds extreme_public_api_effective_profile_summary_v1 into compute_options_hash")
val driver_types_src = file_read("src/compiler/80.driver/driver_types.spl")
expect(driver_types_src).to_contain("use compiler.common.api_publication_activation_v1.{{extreme_public_api_effective_profile_summary_v1}}")
expect(driver_types_src).to_contain("extreme_public_api_effective_profile_summary_v1()")

step("Confirm cached SMF admission in driver_api_interpret.spl consults extreme_public_api_denies_cached_admission_v1")
val interp_src = file_read("src/compiler/80.driver/driver_api_interpret.spl")
expect(interp_src).to_contain("extreme_public_api_denies_cached_admission_v1")
expect(interp_src).to_contain("not extreme_public_api_denies_cached_admission_v1()")
expect(interp_src).to_contain("try_load_smf_cached(path)")

step("Confirm native no-op admission in driver_orchestration.spl consults extreme_public_api_denies_cached_admission_v1")
val orch_src = file_read("src/compiler/80.driver/driver_orchestration.spl")
expect(orch_src).to_contain("extreme_public_api_denies_cached_admission_v1")
expect(orch_src).to_contain("not extreme_public_api_denies_cached_admission_v1()")
expect(orch_src).to_contain("native_noop_admit_v1")
```

</details>

#### fresh decide_api_publication_v1 parity with cached-admission refusal

#### denies a violating bare-builtin public API symbol at robust matching cached-admission refusal

- Evaluate decide_api_publication_v1 for a violating bare-builtin public export under robust deny, warn_only, and off
   - Expected: api_publication_disposition_v1("robust") equals `ApiPublicationDispositionV1.Deny`
   - Expected: fresh_deny.allowed is false
   - Expected: fresh_deny.disposition equals `ApiPublicationDispositionV1.Deny`
   - Expected: fresh_deny.violating_roots equals `1`
   - Expected: fresh_warn.allowed is true
   - Expected: fresh_warn.disposition equals `ApiPublicationDispositionV1.Warn`
   - Expected: fresh_off.allowed is true
- Confirm readiness ledger records G3 CLOSED while preserving honest HOLD on G1


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Evaluate decide_api_publication_v1 for a violating bare-builtin public export under robust deny, warn_only, and off")
val exposure = bare_builtin_public_exposure("e4_parity_fixture", 42)
val routes = joined_export_routes("e4_parity_fixture", 42)

val fresh_deny = decide_api_publication_v1(true, "robust", exposure, routes, nil, false)
expect(api_publication_disposition_v1("robust")).to_equal(ApiPublicationDispositionV1.Deny)
expect(fresh_deny.allowed).to_equal(false)
expect(fresh_deny.disposition).to_equal(ApiPublicationDispositionV1.Deny)
expect(fresh_deny.violating_roots).to_equal(1)

val fresh_warn = decide_api_publication_v1(true, "robust", exposure, routes, nil, true)
expect(fresh_warn.allowed).to_equal(true)
expect(fresh_warn.disposition).to_equal(ApiPublicationDispositionV1.Warn)

val fresh_off = decide_api_publication_v1(false, "robust", exposure, routes, nil, false)
expect(fresh_off.allowed).to_equal(true)
expect(fresh_off.unknown_reasons).to_contain("rule-inactive")

step("Confirm readiness ledger records G3 CLOSED while preserving honest HOLD on G1")
val ledger = file_read("doc/08_tracking/api_surface/extreme_public_api_flip_readiness_2026-12-06.md")
expect(ledger).to_contain("CLOSED (G3)")
expect(ledger).to_contain("HOLD (Not Ready to Flip Default to `deny` at `robust`)")
expect(ledger).to_contain("e4_cache_identity_api_guard_spec.spl")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
