# G7 Signal Relay — Two-Player Cooperative 2D Game

> Validates G7 cooperative session contracts: readiness, role swap preserving

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# G7 Signal Relay — Two-Player Cooperative 2D Game

Validates G7 cooperative session contracts: readiness, role swap preserving

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-G7-RELAY-023 |
| Category | Game Suite |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md |
| Design | doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md |
| Research | doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md |
| Source | `test/03_system/app/game/feature/signal_relay_spec.spl` |
| Updated | 2026-12-20 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates G7 cooperative session contracts: readiness, role swap preserving
device identity, dual pressure plates (and practice assist), authoritative
objective arbitration under fault injection, and reconnect snapshot resync.

## Scope, Assumptions and Preconditions
- **Scope:** `src/app/game_suite/g7_signal_relay.spl` and `examples/11_advanced/game2d/signal_relay/data/game.sdn`.
- **Preconditions:** `SIMPLE_LIB=src/lib` and `bin/simple`.

## Overview
1. Verify both players must be ready and hold pressure plates (or 1 plate in practice assist).
2. Swap roles mid-round and confirm device bindings remain anchored to each player.
3. Inject packet loss/reorder, claim exit authoritatively once, reject duplicate claim, and resync after reconnect.

## Syntax
```simple
use app.game_suite.g7_signal_relay.{SignalRelayGame}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/signal_relay_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Working title `Signal Relay` is internal only; rename before public release.

## Compatibility and limitations
Covers deterministic loopback and fault injection; live LAN qualification and 60-minute soak remain separate host lanes.

## Scenarios

### G7 Signal Relay — Two-Player Cooperative 2D

#### coordinates readiness, role swap, authoritative exit claim, and reconnect resync

- Require both players ready and both pressure plates held in standard mode
   - Expected: game.set_ready("p0", true) is true
   - Expected: game.set_ready("p1", true) is true
   - Expected: game.gate_open() is false
   - Expected: game.gate_open() is true
- Swap roles preserving device IDs, inject faults, and claim objective once
   - Expected: game.lobby.players[0].role_id equals `switch_op`
   - Expected: game.lobby.players[0].device_id equals `kb-p0`
   - Expected: game.claim_exit("p0", 7) is true
   - Expected: game.claim_exit("p1", 8) is false
   - Expected: game.is_complete() is true
- Disconnect and rejoin p1 verifying authoritative resync snapshot
   - Expected: snap.objective_done is true
   - Expected: snap.claimed_by equals `p0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Require both players ready and both pressure plates held in standard mode")
var game = SignalRelayGame.open(G7_MANIFEST, false).unwrap()
expect(game.set_ready("p0", true)).to_equal(true)
expect(game.set_ready("p1", true)).to_equal(true)
game.step_plates(true, false)
expect(game.gate_open()).to_equal(false)
game.step_plates(true, true)
expect(game.gate_open()).to_equal(true)

step("Swap roles preserving device IDs, inject faults, and claim objective once")
game.swap_roles()
expect(game.lobby.players[0].role_id).to_equal("switch_op")
expect(game.lobby.players[0].device_id).to_equal("kb-p0")
game.inject_packet_loss_and_reorder(3, 2)
expect(game.claim_exit("p0", 7)).to_equal(true)
expect(game.claim_exit("p1", 8)).to_equal(false)
expect(game.is_complete()).to_equal(true)

step("Disconnect and rejoin p1 verifying authoritative resync snapshot")
val snap = game.disconnect_and_rejoin("p1").unwrap()
expect(snap.objective_done).to_equal(true)
expect(snap.claimed_by).to_equal("p0")
game.close()
```

</details>

#### allows single-plate gate opening in practice_assist mode

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var game = SignalRelayGame.open(G7_MANIFEST, true).unwrap()
game.step_plates(true, false)
expect(game.gate_open()).to_equal(true)
game.close()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_game_framework.md`
- **Plan:** `doc/03_plan/app/game_platform/simple_game_sdk_web_windows_implementation_plan_2026-12-20.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_sdk_web_windows_design_2026-12-20.md`
- **Research:** `doc/09_report/2026/12/simple_game_sdk_benchmark_and_coverage_audit_2026-12-20.md`


</details>
