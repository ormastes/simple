# G8 Swarm Garden — Dense 2D Action, Shedding & Pick Parity

> Validates G8 dense 2D survival/collection under overload presets: cosmetic

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# G8 Swarm Garden — Dense 2D Action, Shedding & Pick Parity

Validates G8 dense 2D survival/collection under overload presets: cosmetic

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-G8-SWARM-023 |
| Category | Game Suite |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/swarm_garden_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates G8 dense 2D survival/collection under overload presets: cosmetic
particle shedding preserving gameplay scores, CPU/SIMD/GPU-fallback exact
picking parity, device-loss recovery onto Software, and SDN telemetry reports.

## Scope, Assumptions and Preconditions
- **Scope:** `src/app/game_suite/g8_swarm_garden.spl` and `examples/11_advanced/game2d/swarm_garden/data/game.sdn`.
- **Preconditions:** `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Open Swarm Garden under `overload` preset and flood cosmetic queues beyond budget.
2. Confirm cosmetic items shed cleanly while gameplay score commits stay intact.
3. Verify exact CPU == SIMD == GPU-fallback pick parity on dense layered targets.
4. Trigger GPU device loss, verify recovery to Software, and inspect telemetry SDN report.

## Syntax
```simple
use app.game_suite.g8_swarm_garden.{SwarmGardenGame}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/swarm_garden_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Working title `Swarm Garden` is internal only; rename before public release.

## Compatibility and limitations
Executed on software/headless interpreter; physical Vulkan compute crossover benchmarks and 60-minute soak remain separate host lanes.

## Scenarios

### G8 Swarm Garden — Dense 2D Overload & Pick Parity

#### sheds cosmetics under overload, preserves pick parity, and recovers from device loss

- Flood cosmetic particles beyond overload budget and verify shedding count
   - Expected: shed equals `42`
- Verify gameplay scoring commits remain intact and CPU/SIMD/GPU pick parity holds
   - Expected: game.pick_swarm_parity(25.0, 25.0) is true
   - Expected: game.score_gate_pass(15) is true
   - Expected: game.score_gate_pass(20) is true
   - Expected: game.is_complete() is true
- Trigger Vulkan device loss and verify Software fallback + SDN telemetry report
   - Expected: game.trigger_device_loss() is true
   - Expected: render_provider_name(game.provider.effective_provider) equals `software`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Flood cosmetic particles beyond overload budget and verify shedding count")
var game = SwarmGardenGame.open(G8_MANIFEST, "overload").unwrap()
val shed = game.flood_cosmetics(50)
expect(shed).to_equal(42)

step("Verify gameplay scoring commits remain intact and CPU/SIMD/GPU pick parity holds")
expect(game.pick_swarm_parity(25.0, 25.0)).to_equal(true)
expect(game.score_gate_pass(15)).to_equal(true)
expect(game.score_gate_pass(20)).to_equal(true)
expect(game.is_complete()).to_equal(true)

step("Trigger Vulkan device loss and verify Software fallback + SDN telemetry report")
expect(game.trigger_device_loss()).to_equal(true)
expect(render_provider_name(game.provider.effective_provider)).to_equal("software")
val sdn = game.telemetry_sdn()
expect(sdn).to_contain("Swarm Garden (overload)")
expect(sdn).to_contain("fallback_count: 2")
expect(sdn).to_contain("peak_entities: 256")
game.close()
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
