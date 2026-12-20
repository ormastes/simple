# G5 Switchyard Workshop — Native 2D Routing Puzzle

> Validates G5 routing puzzle semantics: non-mutating preview, invalid-crossing

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# G5 Switchyard Workshop — Native 2D Routing Puzzle

Validates G5 routing puzzle semantics: non-mutating preview, invalid-crossing

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-G5-SWITCHYARD-022 |
| Category | Game Suite |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/switchyard_workshop_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates G5 routing puzzle semantics: non-mutating preview, invalid-crossing
rejection, atomic commit, decoupled author undo/redo, abandoned pointer drag,
IME player-label commit, and single-step cart delivery.

## Scope, Assumptions and Preconditions
- **Scope:** `src/app/game_suite/g5_switchyard_workshop.spl` and `examples/11_advanced/game2d/switchyard_workshop/data/game.sdn`.
- **Preconditions:** `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Verify abandoned pointer drag changes zero puzzle edges.
2. Verify preview rejects mismatched junction colors without mutation.
3. Verify atomic commit, undo/redo signature determinism, turntable rotation, and IME label commit.
4. Step simulation and confirm cart delivery completion.

## Syntax
```simple
use app.game_suite.g5_switchyard_workshop.{SwitchyardWorkshopGame}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/switchyard_workshop_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Working title `Switchyard Workshop` is provisional pending formal trademark search.

## Compatibility and limitations
Executed on software/headless interpreter; live touch-drag visual captures remain separate host lanes.

## Scenarios

### G5 Switchyard Workshop — 2D Routing Puzzle

#### preserves state on abandoned drag, rejects invalid routes, and supports undo/redo/IME

- Begin drag with pointer capture and abandon without committing any route
   - Expected: game.router.pointer_captured is true
   - Expected: game.router.pointer_captured is false
   - Expected: game.board_signature() equals `sig0`
- Preview/commit routes, reject color mismatch, and verify undo/redo hash parity
   - Expected: game.commit_route("a", "b", "amber").is_ok() is true
   - Expected: game.preview_route("a", "c", "blue").valid is false
   - Expected: game.commit_route("a", "c", "blue").is_err() is true
   - Expected: game.undo() is true
   - Expected: game.board_signature() equals `sig0`
   - Expected: game.redo() is true
   - Expected: game.board_signature() equals `sig1`
- Commit second route, rotate turntable, commit IME label, and step simulation
   - Expected: game.commit_route("b", "terminal", "amber").is_ok() is true
   - Expected: game.player_label equals `한빛`
   - Expected: game.is_complete() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Begin drag with pointer capture and abandon without committing any route")
var game = SwitchyardWorkshopGame.open(G5_MANIFEST).unwrap()
val sig0 = game.board_signature()
game.begin_drag(4, "piece_amber_1")
expect(game.router.pointer_captured).to_equal(true)
game.abandon_drag(4)
expect(game.router.pointer_captured).to_equal(false)
expect(game.board_signature()).to_equal(sig0)

step("Preview/commit routes, reject color mismatch, and verify undo/redo hash parity")
expect(game.commit_route("a", "b", "amber").is_ok()).to_equal(true)
expect(game.preview_route("a", "c", "blue").valid).to_equal(false)
expect(game.commit_route("a", "c", "blue").is_err()).to_equal(true)
val sig1 = game.board_signature()
expect(game.undo()).to_equal(true)
expect(game.board_signature()).to_equal(sig0)
expect(game.redo()).to_equal(true)
expect(game.board_signature()).to_equal(sig1)

step("Commit second route, rotate turntable, commit IME label, and step simulation")
expect(game.commit_route("b", "terminal", "amber").is_ok()).to_equal(true)
game.rotate_turntable()
game.commit_player_label_ime("한빛")
expect(game.player_label).to_equal("한빛")
game.step_sim()
expect(game.is_complete()).to_equal(true)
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
