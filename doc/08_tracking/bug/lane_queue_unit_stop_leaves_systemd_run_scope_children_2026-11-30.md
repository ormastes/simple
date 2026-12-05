# Stopping a lane queue unit does not stop the `systemd-run --scope` compiles it launched

- **Date:** 2026-11-30
- **Status:** operator procedure fixed (lane rule); no code change
- **Area:** lane tooling (hand-compile queues under `systemd-run --user`)

## What happened (measured)

The P4 lane ran hand compiles from a queue script (`hc2.sh`) in the transient
service `p4lane-hc2`. Each compile ran inside `systemd-run --user --scope -p
MemoryMax=30G`. `systemctl --user stop p4lane-hc2` stopped the queue script.
The scopes it had started are separate units, so they kept running.

Three `engine2d.engine` per-file compiles (started 16:53, 17:03 and 17:41,
each with a 4 h timeout) kept running outside the memory gate. At 18:18 one
of them reached a SPIR-V blob module in engine's closure and grew to its 30G
cap (scope `run-r77c3…`). That was on top of the P4 MIR worker 2 at 66 GB.
Host MemAvailable fell to 2 GB, and at 18:18:49 the lane's own memguard killed
MIR worker 2 at 1,501 of its 2,112 modules.

The object cache and the `build_cache.sdn` rows of both workers survived
(3,302 rows). Worker 2's 1,504 claims got no terminals. P4 resumed as run 13
on only the modules without an object.

## Rule

After stopping any queue unit, list and stop its scopes too:

```
systemctl --user list-units --type=scope
systemctl --user stop run-<id>.scope
```

Do not run a hand compile while a pool worker runs, gated or not.
