# Detail Design: BuildRunner Local Scheduler & Memory Pressure

## Data Structures

See `src/app/buildrunner/local_scheduler_types_v1.spl`:
- `SchedulerConfigV1`: `max_concurrent_links` (1), `max_unknown_heavy` (1), `aging_reserve_threshold_ms` (5000), `recovery_stable_ms` (2000), `start_deadline_ms` (30000), `probe_stale_ms` (10000), `max_history_entries` (64), `cpu_reserve_milli` (0), `configured_max_jobs` (0), `configured_reserve_kib` (0), `managed_mem_limit_kib` (0), `constrained_free_pct` (20), `drain_free_pct` (10), `emergency_free_pct` (5), `recovery_free_pct` (25), `psi_some_constrained_x100` (1000), `psi_full_drain_x100` (500), `cache_bypass_limit` (8).
- `SchedulerCapacitySnapshotV1`: CPU counts/quota/idle/contention in milli-CPUs; host `mem_total_kib`/`mem_available_kib`/`host_reserve_kib`; cgroup `cgroup_readable`/`cgroup_max_kib`/`cgroup_headroom_kib` + `high`/`max`/`oom`/`oom_kill` events; `managed_mem_limit_kib`/`managed_mem_current_kib`; `psi_some_avg10_x100`/`psi_full_avg10_x100` (`-1` when absent); `external_peer_reserved_kib`; `domain_id`; `enforcement_kind`; `sampled_at_ms`.
- `SchedulerActionSpecV1`: `action_id`, `session_id`, `idempotency_key`, `action_class`, `min_cpu_slots`, `max_cpu_slots`, `est_ram_kib`, `expected_duration_ms`, `has_duration_evidence`, `link_slots`, `priority`, `output_lock_key`, `parent_grant_id`, `replayable`, `has_estimate`, `producer_id`, `backend`, `target`, `profile`, `size_bucket`, `lower_memory_hint`, `submitted_at_ms`.
- `SchedulerGrantV1`: `grant_id`, `daemon_generation`, `session_id`, `action_id`, `idempotency_key`, `action_class`, `parent_grant_id`, `scope_id`, `output_lock_key`, `cpu_slots`, `lending_parent_cpu`, `reserved_ram_kib`, `current_ram_kib`, `peak_ram_kib`, `link_slots`, `priority`, `replayable`, `is_heavy`, `is_unknown_heavy`, `expected_duration_ms`, `granted_at_ms`, `start_deadline_ms`, `started`, `cancelled`, `evict_requested`.

## Budget Equations

1. **Effective CPU (milli-CPUs):**
   - `base = min(cpus * 1000, cpu_quota_milli if > 0, configured_max_jobs * 1000 if > 0)`
   - `after_reserve = max(0, base - cpu_reserve_milli - external_cpu_contention_milli)`
   - If `idle_cpu_milli >= 0`: `cap = min(after_reserve, idle_cpu_milli + active_managed_cpu_milli)`
   - Available executable slots = `max(0, (eff_cpu_milli - active_managed_cpu_milli) / 1000)`
2. **Remaining Growth (KiB):**
   - Sum over active top-level grants (`parent_grant_id == ""`):
     - If `not started`: `reserved_ram_kib`
     - If `started` and `current_ram_kib < 0`: `max(reserved_ram_kib, peak_ram_kib)`
     - If `started` and `current_ram_kib >= 0`: `max(max(reserved_ram_kib, peak_ram_kib) - current_ram_kib, reserved_ram_kib / 4)`
3. **Residual RAM (KiB):**
   - Host boundary: `mem_available_kib - host_reserve_kib - external_peer_reserved_kib - remaining_growth`
   - Cgroup boundary (when readable & headroom >= 0): `cgroup_headroom_kib - remaining_growth`
   - Managed boundary (when limit > 0): `managed_mem_limit_kib - managed_mem_current_kib - remaining_growth`
   - Tightest finite boundary determines `(residual_kib, limiting_boundary)`. Stale/missing probe returns `(-1, "unknown_capacity")`.
4. **Standalone Maximum RAM (KiB):**
   - Tightest of `mem_total_kib - host_reserve_kib`, `cgroup_max_kib` (> 0), `managed_mem_limit_kib` (> 0).

## Scheduling & Fairness

- Ready candidates are ordered by:
  1. Lower `score = dominant_share_x10000(session) - age_bonus`, where `dominant_share_x10000 = max(session_cpu_share, session_ram_share) * 100 / session.weight_x100`.
  2. Higher intra-build `priority` (critical path).
  3. Better fit on the scarcer resource / earlier `submitted_at_ms`.
- Aging reservation triggers for the oldest ready heavy action that has waited `>= aging_reserve_threshold_ms`, fits standalone, and is not lock-blocked. While reserved, a smaller candidate may backfill ONLY when:
  - It is NOT blocked by pressure, link cap, output lock, or unknown-heavy cap, AND
  - `has_duration_evidence == true`, AND
  - `expected_duration_ms <= blocker_drain_ms`, AND
  - Admitting it leaves enough headroom or finishes before blockers release the aged action's required RAM/CPU.

## Pressure State Machine

- `normal` -> `constrained`: free ratio < 20% OR PSI some >= 10.0% OR `high` event delta > 0 OR external CPU contention >= 50%.
- `normal`/`constrained` -> `drain`: free ratio < 10% OR PSI full >= 5.0% OR `high` event delta >= 2.
- `*` -> `emergency`: free ratio <= 5% (or residual <= 256 MiB with active grants) OR `max`/`oom`/`oom_kill` event delta > 0 with active grants.
- `constrained`/`drain`/`emergency` -> `recovery`: free ratio >= 25% AND PSI quiet (or absent) AND zero new high/max/oom deltas.
- `recovery` -> `normal`: held in `recovery` for `>= recovery_stable_ms` (default 2000 ms).
- Emergency eviction score (replayable top-level grants only): `reclaim_kib * 4 - priority * 102400 - age_ms` (highest score chosen first).

## Protocol (`std.daemon_sdk` v1)

Request kinds:
- `1`: `PING` (version negotiation + responsiveness)
- `2`: `REGISTER_SESSION`
- `3`: `SUBMIT_ACTION` (returns immediate `granted` or `queued` / `structurally_impossible` / `unknown_capacity_wait` / `lock_conflict`)
- `4`: `ACK_LAUNCH`
- `5`: `HEARTBEAT` (updates live RAM/peak/slot-lending, returns `continue` | `retire_cooperative` | `evict_cancel`)
- `6`: `COMPLETE_ACTION` (generation-fenced reap confirmation + history update)
- `7`: `CANCEL_SESSION` (isolated to one session)
- `8`: `QUERY_STATUS` (diagnostics snapshot)
- `9`: `EXPIRE_OR_RECONCILE` (expire unstarted grants, reconcile dead PIDs)
- `10`: `CLOSE_SESSION`
