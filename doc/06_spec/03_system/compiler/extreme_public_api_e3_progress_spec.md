# Extreme Public API Flip Readiness & E3/AC-8 Remediation Progress

> Verifies the Wave 2 Lane C remediation batch closing flip-readiness blockers G2 and G4 and advancing G1 (E3 exported-stdlib migration Batch 1) while preserving honest HOLD status until full E3 stdlib migration and E4 cache-identity parity land: 1. Confirms G2 closure: `extreme_public_api_effective_profile_summary_v1()` handles `ApiPublicationDispositionV1.Advisory` exhaustively at `SIMPLE_SAFETY_PROFILE=moderate` + `SIMPLE_EXTREME_PUBLIC_API=1`. 2. Confirms G4 closure: `scripts/check/check-api-arch-guard.shs` runs live and exits `0` with `api_arch_guard_symbols=GREEN`, `api_arch_guard_arch=GREEN`, and `api_arch_guard_ok=true`; `baseline.sdn` has zero malformed `{` or docstring false-positive entries and recovers multi-line `export use` and trailing-comma `export` symbols; `quarantine.md` records zero active quarantined specs. 3. Confirms G1 Batch 1: the four non-workaround file-internal `_`-prefixed stdlib helpers are privatized (`fn`, not `pub fn`), and the readiness ledger records exact before/after metrics and remaining exit gates.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Extreme Public API Flip Readiness & E3/AC-8 Remediation Progress

Verifies the Wave 2 Lane C remediation batch closing flip-readiness blockers G2 and G4 and advancing G1 (E3 exported-stdlib migration Batch 1) while preserving honest HOLD status until full E3 stdlib migration and E4 cache-identity parity land: 1. Confirms G2 closure: `extreme_public_api_effective_profile_summary_v1()` handles `ApiPublicationDispositionV1.Advisory` exhaustively at `SIMPLE_SAFETY_PROFILE=moderate` + `SIMPLE_EXTREME_PUBLIC_API=1`. 2. Confirms G4 closure: `scripts/check/check-api-arch-guard.shs` runs live and exits `0` with `api_arch_guard_symbols=GREEN`, `api_arch_guard_arch=GREEN`, and `api_arch_guard_ok=true`; `baseline.sdn` has zero malformed `{` or docstring false-positive entries and recovers multi-line `export use` and trailing-comma `export` symbols; `quarantine.md` records zero active quarantined specs. 3. Confirms G1 Batch 1: the four non-workaround file-internal `_`-prefixed stdlib helpers are privatized (`fn`, not `pub fn`), and the readiness ledger records exact before/after metrics and remaining exit gates.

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
| Source | `test/03_system/compiler/extreme_public_api_e3_progress_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies the Wave 2 Lane C remediation batch closing flip-readiness blockers G2
and G4 and advancing G1 (E3 exported-stdlib migration Batch 1) while preserving
honest HOLD status until full E3 stdlib migration and E4 cache-identity parity
land:
1. Confirms G2 closure: `extreme_public_api_effective_profile_summary_v1()`
   handles `ApiPublicationDispositionV1.Advisory` exhaustively at
   `SIMPLE_SAFETY_PROFILE=moderate` + `SIMPLE_EXTREME_PUBLIC_API=1`.
2. Confirms G4 closure: `scripts/check/check-api-arch-guard.shs` runs live and
   exits `0` with `api_arch_guard_symbols=GREEN`, `api_arch_guard_arch=GREEN`,
   and `api_arch_guard_ok=true`; `baseline.sdn` has zero malformed `{` or
   docstring false-positive entries and recovers multi-line `export use` and
   trailing-comma `export` symbols; `quarantine.md` records zero active
   quarantined specs.
3. Confirms G1 Batch 1: the four non-workaround file-internal `_`-prefixed
   stdlib helpers are privatized (`fn`, not `pub fn`), and the readiness ledger
   records exact before/after metrics and remaining exit gates.

## Syntax
```simple
use compiler.common.api_publication_activation_v1.{
    extreme_public_api_effective_profile_summary_v1
}
use compiler.common.api_publication_decision_v1.{
    ApiPublicationDispositionV1,
    api_publication_disposition_v1
}
use std.nogc_sync_mut.io.process_ops.{process_run}
```

## Operator workflow
```bash
SIMPLE_LIB=src bin/local/simple test test/03_system/compiler/extreme_public_api_e3_progress_spec.spl
```

## Compatibility and limitations
Spawns isolated child processes via `env` and `sh` through
`std.nogc_sync_mut.io.process_ops.process_run` to validate profile summaries and
the live AC-8 guard without mutating the parent runner environment.

## Scenarios

### Extreme public API flip readiness and E3/AC-8 remediation progress

#### G2 disposition summary exhaustiveness at moderate profile

#### maps moderate with SIMPLE_EXTREME_PUBLIC_API=1 to advisory without refusing cached admission

- Verify api_publication_disposition_v1 maps moderate to Advisory
   - Expected: api_publication_disposition_v1("moderate") equals `ApiPublicationDispositionV1.Advisory`
- Run isolated activation probe with SIMPLE_EXTREME_PUBLIC_API=1 and SIMPLE_SAFETY_PROFILE=moderate
   - Expected: code equals `0`
- Verify advisory summary and non-refusal of cached admission


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify api_publication_disposition_v1 maps moderate to Advisory")
expect(api_publication_disposition_v1("moderate")).to_equal(ApiPublicationDispositionV1.Advisory)

step("Run isolated activation probe with SIMPLE_EXTREME_PUBLIC_API=1 and SIMPLE_SAFETY_PROFILE=moderate")
val (out, code) = run_moderate_advisory_probe()
expect(code).to_equal(0)

step("Verify advisory summary and non-refusal of cached admission")
expect(out).to_contain("active=true")
expect(out).to_contain("warn_only=false")
expect(out).to_contain("denies_cached_admission=false")
expect(out).to_contain("summary=profile=moderate flag=1 disposition=advisory denies_cached_admission=false")
```

</details>

#### G4 AC-8 surface guard repair, baseline cleanliness, and quarantine clearance

#### passes scripts/check/check-api-arch-guard.shs live with all three GREEN verdict markers

- Execute sh scripts/check/check-api-arch-guard.shs
   - Expected: code equals `0`
- Confirm symbol diff, arch-doc parity, and overall guard markers are GREEN


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Execute sh scripts/check/check-api-arch-guard.shs")
val (stdout, stderr, code) = process_run("sh", ["scripts/check/check-api-arch-guard.shs"])
val combined = stdout + "\n" + stderr
expect(code).to_equal(0)

step("Confirm symbol diff, arch-doc parity, and overall guard markers are GREEN")
expect(combined).to_contain("api_arch_guard_symbols=GREEN")
expect(combined).to_contain("api_arch_guard_arch=GREEN")
expect(combined).to_contain("api_arch_guard_ok=true")
```

</details>

#### maintains a clean baseline without malformed or docstring symbols and clears quarantine

- Inspect doc/08_tracking/api_surface/baseline.sdn for recovered exports and zero malformed entries
   - Expected: baseline does not contain `symbol = foo.Baz`
   - Expected: baseline does not contain `symbol = use `
   - Expected: baseline does not contain `{`
- Verify doc/08_tracking/api_surface/quarantine.md records zero active quarantined specs


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect doc/08_tracking/api_surface/baseline.sdn for recovered exports and zero malformed entries")
val baseline = file_read("doc/08_tracking/api_surface/baseline.sdn")
expect(baseline).to_contain("path = src/lib/nogc_sync_mut/http/limits.spl")
expect(baseline).to_contain("symbol = HttpLimits")
expect(baseline).to_contain("path = src/lib/nogc_sync_mut/http/path_security.spl")
expect(baseline).to_contain("symbol = validate_static_path")
expect(baseline).to_contain("path = src/app/cli/bootstrap_surface_inspection_route_v1.spl")
expect(baseline).to_contain("symbol = run_bootstrap_surface_inspection_v1")
expect(baseline.contains("symbol = foo.Baz")).to_equal(false)
expect(baseline.contains("symbol = use ")).to_equal(false)
expect(baseline.contains("{")).to_equal(false)

step("Verify doc/08_tracking/api_surface/quarantine.md records zero active quarantined specs")
val quarantine = file_read("doc/08_tracking/api_surface/quarantine.md")
expect(quarantine).to_contain("0 active quarantined specs")
```

</details>

#### G1 Batch 1 stdlib privatization and readiness ledger update

#### privatizes the four non-workaround file-internal stdlib helpers and updates the readiness ledger

- Verify the four privatized file-internal helpers no longer carry pub fn
   - Expected: compress_src does not contain `pub fn _validate_options(`
   - Expected: selectors_src does not contain `pub fn _has_top_level_double_colon(`
   - Expected: event_src does not contain `pub fn _event_with_page_payload(`
   - Expected: event_src does not contain `pub fn _event_execute_page_action(`
- Verify readiness ledger records before/after metrics, G2/G4 closure, and honest HOLD verdict


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify the four privatized file-internal helpers no longer carry pub fn")
val compress_src = file_read("src/lib/common/compress/utilities.spl")
expect(compress_src).to_contain("fn _validate_options(")
expect(compress_src.contains("pub fn _validate_options(")).to_equal(false)

val selectors_src = file_read("src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core_selectors.spl")
expect(selectors_src).to_contain("fn _has_top_level_double_colon(")
expect(selectors_src.contains("pub fn _has_top_level_double_colon(")).to_equal(false)

val event_src = file_read("src/lib/gc_async_mut/gpu/browser_engine/script/event_api.spl")
expect(event_src).to_contain("fn _event_with_page_payload(")
expect(event_src.contains("pub fn _event_with_page_payload(")).to_equal(false)
expect(event_src).to_contain("fn _event_execute_page_action(")
expect(event_src.contains("pub fn _event_execute_page_action(")).to_equal(false)

step("Verify readiness ledger records before/after metrics, G2/G4 closure, and honest HOLD verdict")
val ledger = file_read("doc/08_tracking/api_surface/extreme_public_api_flip_readiness_2026-12-06.md")
expect(ledger).to_contain("HOLD (Not Ready to Flip Default to `deny` at `robust`)")
expect(ledger).to_contain("CLOSED (G2)")
expect(ledger).to_contain("CLOSED (G4)")
expect(ledger).to_contain("13,764")
expect(ledger).to_contain("639 (639 unique)")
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
