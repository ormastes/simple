# Loopback Authoritative Network Session, Race Arbitration & Rejoin Durability

> This specification validates deterministic multi-client `LoopbackChannel`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Loopback Authoritative Network Session, Race Arbitration & Rejoin Durability

This specification validates deterministic multi-client `LoopbackChannel`

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #GAME-NET-012 |
| Category | Game Framework |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_game_framework.md |
| Plan | doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md |
| Design | doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md |
| Research | doc/01_research/local/simple_game_framework.md |
| Source | `test/03_system/app/game/feature/network_session_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
This specification validates deterministic multi-client `LoopbackChannel`
session simulation using `AuthoritativeSession`: concurrent coin claims resolve
to a single winner under simulated network latency, and disconnect/rejoin restores
the player's committed score and active checkpoint.

## Scope, Assumptions and Preconditions
- **Scope:** `AuthoritativeSession.host`, `join`, `send_client_input`, `tick`, `disconnect`, `rejoin`.
- **Preconditions:** Canonical Coin Garden manifest on disk (`examples/11_advanced/game2d/coin_garden/data/game.sdn`).

## Overview
1. Host `AuthoritativeSession` with 24 ms latency and 8 ms jitter over `LoopbackChannel` + `VirtualClock`.
2. Join two clients (`alice`, `bob`) and drive both concurrently across `coin_1`.
3. Assert `coin_1` is claimed at most once (`total_claims_for("coin_1") == 1`) with a single winner.
4. Advance winner to `midway`, call `disconnect` followed by `rejoin`, and assert prior score and `"midway"` checkpoint survive intact.

## Syntax
```simple
use std.game_net.{AuthoritativeSession}
```

## Operator workflow and Verification
```bash
SIMPLE_LIB=src/lib bin/simple test test/03_system/app/game/feature/network_session_spec.spl --mode=interpreter
```

## Troubleshooting and Evidence
- Deterministic seed + `VirtualClock` make latency/jitter packet ordering reproducible across runs.
- Pickup arbitration commits server-side before broadcasting, eliminating duplicate score credits.
- Retained evidence: single winner ID, `total_claims_for("coin_1") == 1`, and restored post-rejoin score/checkpoint.

## Compatibility and limitations
Exercises in-memory deterministic `LoopbackChannel` transport without OS sockets.

## Scenarios

### Loopback Authoritative Network Session

#### arbitrates concurrent coin_1 touch to 1 winner under latency and preserves state across disconnect/rejoin

- Host loopback AuthoritativeSession with 24ms latency and 8ms jitter
- Drive both alice and bob right across coin_1 for 55 virtual-clock ticks
   - Expected: sess.total_claims_for("coin_1") equals `1`
   - Expected: winner >= 0 is true
   - Expected: sess.client_score(winner) >= 1 is true
   - Expected: sess.client_score(loser) equals `0`
- Advance winner to midway checkpoint, disconnect, rejoin, and check restored state
   - Expected: cp_before_drop equals `midway`
   - Expected: rejoined_id equals `winner`
   - Expected: sess.client_score(rejoined_id) equals `score_before_drop`
   - Expected: sess.client_checkpoint(rejoined_id) equals `midway`


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GAME-012
step("Host loopback AuthoritativeSession with 24ms latency and 8ms jitter")
var sess = AuthoritativeSession.host(COIN_GARDEN_MANIFEST, 42, 24u64, 8u64).unwrap()
val alice = sess.join("alice")
val bob = sess.join("bob")

step("Drive both alice and bob right across coin_1 for 55 virtual-clock ticks")
var t: i64 = 0
while t < 55:
    val f = action_frame_from_controller(1.0, 0.0, false, false, false, false, InputContext.Gameplay)
    sess.send_client_input(alice, f)
    sess.send_client_input(bob, f)
    sess.tick(16u64)
    t = t + 1

val winner = sess.winner_client_for("coin_1")
val loser = if winner == alice: bob else: alice
# oracle: coin_1 claimed strictly once by a single authoritative winner
expect(sess.total_claims_for("coin_1")).to_equal(1)
expect(winner >= 0).to_equal(true)
expect(sess.client_score(winner) >= 1).to_equal(true)
expect(sess.client_score(loser)).to_equal(0)

step("Advance winner to midway checkpoint, disconnect, rejoin, and check restored state")
var t2: i64 = 0
while t2 < 110:
    val f_win = action_frame_from_controller(1.0, 0.0, false, false, false, false, InputContext.Gameplay)
    sess.send_client_input(winner, f_win)
    sess.tick(16u64)
    t2 = t2 + 1
val score_before_drop = sess.client_score(winner)
val cp_before_drop = sess.client_checkpoint(winner)
expect(cp_before_drop).to_equal("midway")

val winner_name = if winner == alice: "alice" else: "bob"
sess.disconnect(winner)
sess.tick(16u64)
val rejoined_id = sess.rejoin(winner_name)
# oracle: rejoining restores exact prior client slot, score, and midway checkpoint
expect(rejoined_id).to_equal(winner)
expect(sess.client_score(rejoined_id)).to_equal(score_before_drop)
expect(sess.client_checkpoint(rejoined_id)).to_equal("midway")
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
- **Plan:** `doc/03_plan/app/game_platform/simple_game_framework_carbon_review_replan_2026-12-06.md`
- **Design:** `doc/05_design/app/game_platform/simple_game_framework_carbon_architecture_v1.md`
- **Research:** `doc/01_research/local/simple_game_framework.md`


</details>
