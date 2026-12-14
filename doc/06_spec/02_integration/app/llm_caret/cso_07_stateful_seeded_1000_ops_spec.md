# CSO-07: Stateful Seeded 1,000-Op Single-Writer Pane Mux & Cached Switch Benchmark

Integration stateful specification covering `REQ-CSO-07` (`caret_pane_mux_v1` and `remote_pane_writer_v1`).

## Scenarios Verified

1. **1,000 Deterministic Seeded Operations Across 5 Logical Hosts**: Exercises `attach`, `detach`, `take_control`, `release`, `input`, `resize`, `output_burst`, `reorder`, `switch`, and `restart` over 5 sessions and 4 clients, asserting at every single step:
   - `active_writers <= 1` per `(session_id, generation)`
   - Valid inputs land strictly in the targeted `(session_id, generation)`
   - Viewers and expired/stale leases never mutate PTY dimensions or apply input
   - Bounded per-client queues never exceed `64` frames or `262,144` bytes
2. **50-Session Cached-Frame Switch Benchmark**: Populates 50 sessions across 5 logical hosts and times 100 cached-frame selection lookups via `sosix_time_now_monotonic_ms`, asserting `p95 <= 100 ms`.
