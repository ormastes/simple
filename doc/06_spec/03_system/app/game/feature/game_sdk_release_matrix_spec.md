# Game SDK Release Matrix — All 8 Games & A01–A24 Contract Check

> Release-gate manifest check validating all 8 game projects (G1–G8) and both

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Game SDK Release Matrix — All 8 Games & A01–A24 Contract Check

Release-gate manifest check validating all 8 game projects (G1–G8) and both

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-SDK-MATRIX-024 |
| Category | Game SDK |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/game_sdk_release_matrix_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Release-gate manifest check validating all 8 game projects (G1–G8) and both
extended benchmark exercise scenes parse cleanly under `schema_sdn` v1 and
resolve all required SDK public entry points.

## Scope, Assumptions and Preconditions
- **Scope:** All 10 game/exercise manifests under `examples/11_advanced/game{2d,3d}/`.
- **Preconditions:** `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Parse and validate all 8 primary game manifests and both G1/G4 exercise manifests.
2. Verify each manifest declares valid dimension (2 or 3), schema version 1, and startup scene.
3. Verify each startup scene passes two-pass `parse_scene_sdn` validation.

## Syntax
```simple
use std.game.{parse_game_manifest_sdn, parse_scene_sdn}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/game_sdk_release_matrix_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Public names for G1, G2, G4, G6, G7, G8 must be renamed before external release per the 2026-12-20 audit.

## Compatibility and limitations
Validates project schemas and public contracts; physical desktop/GPU/Unreal 5.9/playtest evidence is tracked honestly in `doc/09_report/2026/12/simple_game_sdk_qualification_evidence_2026-12-20.md`.

## Scenarios

### Game SDK Release Matrix (G1-G8 + Exercises)

#### validates all 8 primary game manifests and both extended exercise scenes

- Validate 2D games and G1 irrigation terrace exercise
   - Expected: _validate_project("examples/11_advanced/game2d/coin_garden/data/game.sdn", "examples/11_advanced/game2d/coin_garden/data/course.sdn", 2) is true
   - Expected: _validate_project("examples/11_advanced/game2d/coin_garden/data/game_terrace.sdn", "examples/11_advanced/game2d/coin_garden/data/irrigation_terrace.sdn", 2) is true
   - Expected: _validate_project("examples/11_advanced/game2d/switchyard_workshop/data/game.sdn", "examples/11_advanced/game2d/switchyard_workshop/data/workshop.sdn", 2) is true
   - Expected: _validate_project("examples/11_advanced/game2d/signal_relay/data/game.sdn", "examples/11_advanced/game2d/signal_relay/data/greenhouse.sdn", 2) is true
   - Expected: _validate_project("examples/11_advanced/game2d/swarm_garden/data/game.sdn", "examples/11_advanced/game2d/swarm_garden/data/meadow_swarm.sdn", 2) is true
- Validate 3D/2.5D games and G4 scaffold mastery exercise
   - Expected: _validate_project("examples/11_advanced/game3d/lantern_borough/data/game.sdn", "examples/11_advanced/game3d/lantern_borough/data/courtyard.sdn", 3) is true
   - Expected: _validate_project("examples/11_advanced/game3d/prism_range/data/game.sdn", "examples/11_advanced/game3d/prism_range/data/gallery.sdn", 3) is true
   - Expected: _validate_project("examples/11_advanced/game3d/sky_steps/data/game.sdn", "examples/11_advanced/game3d/sky_steps/data/course.sdn", 3) is true
   - Expected: _validate_project("examples/11_advanced/game3d/sky_steps/data/game_scaffold.sdn", "examples/11_advanced/game3d/sky_steps/data/scaffold_mastery.sdn", 3) is true
   - Expected: _validate_project("examples/11_advanced/game3d/cloud_circuit/data/game.sdn", "examples/11_advanced/game3d/cloud_circuit/data/circuit.sdn", 3) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Validate 2D games and G1 irrigation terrace exercise")
expect(_validate_project("examples/11_advanced/game2d/coin_garden/data/game.sdn", "examples/11_advanced/game2d/coin_garden/data/course.sdn", 2)).to_equal(true)
expect(_validate_project("examples/11_advanced/game2d/coin_garden/data/game_terrace.sdn", "examples/11_advanced/game2d/coin_garden/data/irrigation_terrace.sdn", 2)).to_equal(true)
expect(_validate_project("examples/11_advanced/game2d/switchyard_workshop/data/game.sdn", "examples/11_advanced/game2d/switchyard_workshop/data/workshop.sdn", 2)).to_equal(true)
expect(_validate_project("examples/11_advanced/game2d/signal_relay/data/game.sdn", "examples/11_advanced/game2d/signal_relay/data/greenhouse.sdn", 2)).to_equal(true)
expect(_validate_project("examples/11_advanced/game2d/swarm_garden/data/game.sdn", "examples/11_advanced/game2d/swarm_garden/data/meadow_swarm.sdn", 2)).to_equal(true)

step("Validate 3D/2.5D games and G4 scaffold mastery exercise")
expect(_validate_project("examples/11_advanced/game3d/lantern_borough/data/game.sdn", "examples/11_advanced/game3d/lantern_borough/data/courtyard.sdn", 3)).to_equal(true)
expect(_validate_project("examples/11_advanced/game3d/prism_range/data/game.sdn", "examples/11_advanced/game3d/prism_range/data/gallery.sdn", 3)).to_equal(true)
expect(_validate_project("examples/11_advanced/game3d/sky_steps/data/game.sdn", "examples/11_advanced/game3d/sky_steps/data/course.sdn", 3)).to_equal(true)
expect(_validate_project("examples/11_advanced/game3d/sky_steps/data/game_scaffold.sdn", "examples/11_advanced/game3d/sky_steps/data/scaffold_mastery.sdn", 3)).to_equal(true)
expect(_validate_project("examples/11_advanced/game3d/cloud_circuit/data/game.sdn", "examples/11_advanced/game3d/cloud_circuit/data/circuit.sdn", 3)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md`
- **Research:** `doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md`


</details>
