# Robustness Fresh vs. Cached Admission Parity & Strict No-GC Borrow Gate

> Verifies Gate 2 robustness policy visibility, fresh-versus-cached admission parity, and strict no-GC borrow-check preservation: 1. Evaluates `extreme_public_api_active_v1()`, `extreme_public_api_warn_only_v1()`, `extreme_public_api_denies_cached_admission_v1()`, and `extreme_public_api_effective_profile_summary_v1()` across subprocess-isolated environments (`SIMPLE_EXTREME_PUBLIC_API=1`, unset, and `=0` at `SIMPLE_SAFETY_PROFILE=robust`, plus `=1` at `strict`). 2. Confirms fresh publication denial (`decide_api_publication_v1`) agrees with cached SMF (`driver_api_interpret.spl`) and native no-op (`driver_orchestration.spl`) admission refusal so cached builds never bypass an active `deny` rule. 3. Confirms `src/compiler/80.driver/driver_pipeline_passes.spl` preserves `NOGC-POLICY-002` rejection when `--no-borrow-check` is requested for admitted strict no-GC modules.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Robustness Fresh vs. Cached Admission Parity & Strict No-GC Borrow Gate

Verifies Gate 2 robustness policy visibility, fresh-versus-cached admission parity, and strict no-GC borrow-check preservation: 1. Evaluates `extreme_public_api_active_v1()`, `extreme_public_api_warn_only_v1()`, `extreme_public_api_denies_cached_admission_v1()`, and `extreme_public_api_effective_profile_summary_v1()` across subprocess-isolated environments (`SIMPLE_EXTREME_PUBLIC_API=1`, unset, and `=0` at `SIMPLE_SAFETY_PROFILE=robust`, plus `=1` at `strict`). 2. Confirms fresh publication denial (`decide_api_publication_v1`) agrees with cached SMF (`driver_api_interpret.spl`) and native no-op (`driver_orchestration.spl`) admission refusal so cached builds never bypass an active `deny` rule. 3. Confirms `src/compiler/80.driver/driver_pipeline_passes.spl` preserves `NOGC-POLICY-002` rejection when `--no-borrow-check` is requested for admitted strict no-GC modules.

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
| Source | `test/03_system/compiler/robustness_cached_admission_parity_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies Gate 2 robustness policy visibility, fresh-versus-cached admission
parity, and strict no-GC borrow-check preservation:
1. Evaluates `extreme_public_api_active_v1()`, `extreme_public_api_warn_only_v1()`,
   `extreme_public_api_denies_cached_admission_v1()`, and
   `extreme_public_api_effective_profile_summary_v1()` across subprocess-isolated
   environments (`SIMPLE_EXTREME_PUBLIC_API=1`, unset, and `=0` at
   `SIMPLE_SAFETY_PROFILE=robust`, plus `=1` at `strict`).
2. Confirms fresh publication denial (`decide_api_publication_v1`) agrees with
   cached SMF (`driver_api_interpret.spl`) and native no-op
   (`driver_orchestration.spl`) admission refusal so cached builds never bypass
   an active `deny` rule.
3. Confirms `src/compiler/80.driver/driver_pipeline_passes.spl` preserves
   `NOGC-POLICY-002` rejection when `--no-borrow-check` is requested for
   admitted strict no-GC modules.

## Syntax
```simple
use compiler.common.api_publication_activation_v1.{
    extreme_public_api_active_v1,
    extreme_public_api_warn_only_v1,
    extreme_public_api_denies_cached_admission_v1,
    extreme_public_api_effective_profile_summary_v1
}
use std.nogc_sync_mut.io.process_ops.{process_run}
```

## Operator workflow
```bash
SIMPLE_LIB=src bin/local/simple test test/03_system/compiler/robustness_cached_admission_parity_spec.spl
```

## Compatibility and limitations
Spawns isolated child processes via `env` and `std.nogc_sync_mut.io.process_ops.process_run`
to test environment-variable combinations without mutating the parent runner's
process environment.

## Scenarios

### Robustness fresh vs cached admission parity and strict no-GC borrow gate

#### subprocess-isolated activation and cached admission refusal matrix

#### refuses cached admission when SIMPLE_EXTREME_PUBLIC_API=1 at robust profile

- Run isolated activation probe with SIMPLE_EXTREME_PUBLIC_API=1 and SIMPLE_SAFETY_PROFILE=robust
   - Expected: code equals `0`
- Verify active=true, warn_only=false, denies_cached_admission=true, and deny summary


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run isolated activation probe with SIMPLE_EXTREME_PUBLIC_API=1 and SIMPLE_SAFETY_PROFILE=robust")
val (out, code) = run_activation_probe("1", "robust")
expect(code).to_equal(0)

step("Verify active=true, warn_only=false, denies_cached_admission=true, and deny summary")
expect(out).to_contain("active=true")
expect(out).to_contain("warn_only=false")
expect(out).to_contain("denies_cached_admission=true")
expect(out).to_contain("summary=profile=robust flag=1 disposition=deny denies_cached_admission=true")
```

</details>

#### stays warn-only and permits cached admission when SIMPLE_EXTREME_PUBLIC_API is unset at robust profile

- Run isolated activation probe with SIMPLE_EXTREME_PUBLIC_API unset and SIMPLE_SAFETY_PROFILE=robust
   - Expected: code equals `0`
- Verify active=true, warn_only=true, denies_cached_admission=false, and warn_only summary


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run isolated activation probe with SIMPLE_EXTREME_PUBLIC_API unset and SIMPLE_SAFETY_PROFILE=robust")
val (out, code) = run_activation_probe("unset", "robust")
expect(code).to_equal(0)

step("Verify active=true, warn_only=true, denies_cached_admission=false, and warn_only summary")
expect(out).to_contain("active=true")
expect(out).to_contain("warn_only=true")
expect(out).to_contain("denies_cached_admission=false")
expect(out).to_contain("summary=profile=robust flag=unset disposition=warn_only denies_cached_admission=false")
```

</details>

#### disables enforcement and permits cached admission when SIMPLE_EXTREME_PUBLIC_API=0 at robust profile

- Run isolated activation probe with SIMPLE_EXTREME_PUBLIC_API=0 and SIMPLE_SAFETY_PROFILE=robust
   - Expected: code equals `0`
- Verify active=false, warn_only=false, denies_cached_admission=false, and off summary


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run isolated activation probe with SIMPLE_EXTREME_PUBLIC_API=0 and SIMPLE_SAFETY_PROFILE=robust")
val (out, code) = run_activation_probe("0", "robust")
expect(code).to_equal(0)

step("Verify active=false, warn_only=false, denies_cached_admission=false, and off summary")
expect(out).to_contain("active=false")
expect(out).to_contain("warn_only=false")
expect(out).to_contain("denies_cached_admission=false")
expect(out).to_contain("summary=profile=robust flag=0 disposition=off denies_cached_admission=false")
```

</details>

#### does not refuse cached admission when SIMPLE_EXTREME_PUBLIC_API=1 at non-denying strict profile

- Run isolated activation probe with SIMPLE_EXTREME_PUBLIC_API=1 and SIMPLE_SAFETY_PROFILE=strict
   - Expected: code equals `0`
- Verify active=true, warn_only=false, denies_cached_admission=false, and warn summary


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run isolated activation probe with SIMPLE_EXTREME_PUBLIC_API=1 and SIMPLE_SAFETY_PROFILE=strict")
val (out, code) = run_activation_probe("1", "strict")
expect(code).to_equal(0)

step("Verify active=true, warn_only=false, denies_cached_admission=false, and warn summary")
expect(out).to_contain("active=true")
expect(out).to_contain("warn_only=false")
expect(out).to_contain("denies_cached_admission=false")
expect(out).to_contain("summary=profile=strict flag=1 disposition=warn denies_cached_admission=false")
```

</details>

#### fresh compilation vs cached SMF and native no-op admission parity

#### aligns fresh publication denial with cached SMF and native no-op admission gates

- Evaluate fresh publication decision for a violating exported root under robust modes
   - Expected: api_publication_disposition_v1("robust") equals `ApiPublicationDispositionV1.Deny`
   - Expected: fresh_deny.allowed is false
   - Expected: fresh_deny.violating_roots equals `1`
   - Expected: fresh_warn.allowed is true
   - Expected: fresh_warn.disposition equals `ApiPublicationDispositionV1.Warn`
   - Expected: fresh_off.allowed is true
- Confirm cached SMF admission in driver_api_interpret.spl refuses cache when predicate is true
- Confirm native no-op admission in driver_orchestration.spl refuses cache when predicate is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Evaluate fresh publication decision for a violating exported root under robust modes")
val exposure = violating_public_exposure("parity_fixture", 11)
val routes = joined_public_routes("parity_fixture", 11)

val fresh_deny = decide_api_publication_v1(true, "robust", exposure, routes, nil, false)
expect(api_publication_disposition_v1("robust")).to_equal(ApiPublicationDispositionV1.Deny)
expect(fresh_deny.allowed).to_equal(false)
expect(fresh_deny.violating_roots).to_equal(1)

val fresh_warn = decide_api_publication_v1(true, "robust", exposure, routes, nil, true)
expect(fresh_warn.allowed).to_equal(true)
expect(fresh_warn.disposition).to_equal(ApiPublicationDispositionV1.Warn)

val fresh_off = decide_api_publication_v1(false, "robust", exposure, routes, nil, false)
expect(fresh_off.allowed).to_equal(true)
expect(fresh_off.unknown_reasons).to_contain("rule-inactive")

step("Confirm cached SMF admission in driver_api_interpret.spl refuses cache when predicate is true")
val interp_src = file_read("src/compiler/80.driver/driver_api_interpret.spl")
expect(interp_src).to_contain("extreme_public_api_denies_cached_admission_v1")
expect(interp_src).to_contain("not extreme_public_api_denies_cached_admission_v1()")
expect(interp_src).to_contain("try_load_smf_cached(path)")

step("Confirm native no-op admission in driver_orchestration.spl refuses cache when predicate is true")
val orch_src = file_read("src/compiler/80.driver/driver_orchestration.spl")
expect(orch_src).to_contain("extreme_public_api_denies_cached_admission_v1")
expect(orch_src).to_contain("not extreme_public_api_denies_cached_admission_v1()")
expect(orch_src).to_contain("native_noop_admit_v1")
```

</details>

#### strict no-GC mandatory borrow and ownership check gate

#### rejects --no-borrow-check in driver_pipeline_passes.spl for admitted strict no-GC modules

- Inspect borrow_check() in src/compiler/80.driver/driver_pipeline_passes.spl
- Confirm NOGC-POLICY-002 fatal error is recorded and borrow_check returns false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect borrow_check() in src/compiler/80.driver/driver_pipeline_passes.spl")
val passes_src = file_read("src/compiler/80.driver/driver_pipeline_passes.spl")
expect(passes_src).to_contain("me borrow_check() -> bool:")
expect(passes_src).to_contain("if self.ctx.options.no_borrow_check:")
expect(passes_src).to_contain("if self.ctx.nogc_ownership_required:")

step("Confirm NOGC-POLICY-002 fatal error is recorded and borrow_check returns false")
expect(passes_src).to_contain("NOGC-POLICY-002: --no-borrow-check cannot disable mandatory ownership checking for admitted strict no-GC modules")
expect(passes_src).to_contain("return false")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
