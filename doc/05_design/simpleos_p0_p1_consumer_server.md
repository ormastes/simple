# Detail Design: SimpleOS P0–P1 Wave 1 (F02, §5.1, §7, F03)

## 1. Plugin Admission (`src/lib/common/plugin/negotiation.spl`)
- `IfaceDigestPinV1 { iface_name, major, minor, abi_digest }` pins accepted alternate digests strictly per `(name, major, minor)`.
- `negotiate_scoped(host, answer, scoped_pins)` mirrors `negotiate(...)` except alternate digests must match a scoped pin entry.
- `verdict_admits_native_execution(verdict)` returns `true` only for `NegotiateVerdict.Ok`; `OkAbiDeferred` is planning-only.

## 2. AppInterface & Locality (`authority.spl`, `runtime.spl`, `service_contract.spl`)
- `authority_parse_policy_sdn(sdn_source)` parses `policy.default` (must be `"deny"`), `regions`, `resource_rules`, and `operation_rules`.
- `AppInterfaceRuntime.record_command_outcome` evicts the oldest entry when `dedupe_log.len() >= APP_DEDUPE_MAX_ENTRIES` (256).
- `ExecutionLocality` / `SosixOperationLocality` classify each operation as `Local`, `Remote`, `ReadOnly`, or `Unsupported(reason)`. Remote operations fail closed when unreachable instead of falling back locally.

## 3. SDK Driver Mapping (`manifest.spl`, `registry.spl`)
- `driver_class_to_os_class_id(cls, serial_subtype)` explicitly maps `Block->1`, `Net->2`, `Gpu->3`, `Char+serial->4`, `Input->5`, `Display->6`, `Audio->7`, rejecting non-serial `Char` and unmapped classes without ordinal casts.
- `DriverRegistry` adds `suspend_at`, `resume_at`, `ioctl_at`, and `unregister_at`.

## 4. Instance-Aware Device Registry (`src/os/services/device_registry/registry.spl`)
- Keyed by `(class_id, instance_id)` across 64 reusable slots (`reg_active[i] == false` slots are recycled).
- Tracks `boot_id`, monotonic `attachment_generation`, `is_default`, global `reg_revision`, and a 64-entry circular watch ring (`WATCH_RING_CAPACITY = 64`).
- `registry_watch(class_filter, since_revision)` emits `Changes(events, current_rev)` or `ResyncRequired(current_rev)` if the caller fell behind the retained ring or passed a future revision.
- Legacy `registry_register` binds instance `0`; `registry_lookup` returns the configured default instance or deterministic lowest active `instance_id`.

## 5. Reconciled Grant Pool & Supervisor (`device_grant_policy.spl`, `supervisor.spl`)
- `ManagedDeviceGrantBroker` stores `grants: [ManagedDeviceGrant]`, `capacity: u64`, `reserved_slots: u64`, and active reservation tokens.
- `create()` keeps `capacity: 4` for backwards compatibility; `for_default_profile()` uses `capacity: 64`.
- `reserve_slot()` atomically reserves capacity; `commit_reserved_issue(token, req)` consumes the token and auto-releases on validation/duplicate-BDF failure.
- `supervisor_register_managed` reconciles supervised drivers through the 64-slot broker, reuses inactive supervisor slots, and rolls back on failure. `supervisor_revoke_and_quarantine` revokes broker authority and marks the slot quarantined before respawn.

## 6. NVMe Queue-Owned Completion & Health (`nvme_async.spl`, `nvme_health.spl`)
- Strictly MDSOC-only: no ECS, UI, or SDN parsing.
- `NvmeCompletionDispatcher` owns `(queue_id, queue_epoch, max_inflight)` in-flight operations keyed by `cmd_id`. Rejects duplicate active `cmd_id`, returns `would-block` at capacity, rejects stale `queue_epoch`/unknown `cmd_id` (counting `rejected_stale_count`), handles out-of-order completions, supports `cancel_op`, and `quiesce_and_advance_epoch()` aborts all in-flight ops and advances the epoch.
- `nvme_parse_smart_health_log(buf)` validates `>= 512` bytes and decodes NVMe spec byte offsets (0 critical warning, 1..2 temp K -> C, 3 spare %, 4 threshold %, 5 wear %, 32..39 read units, 48..55 write units, 160..167 media errors, 176..183 err log entries).
- `nvme_parse_namespace_durable_id(nsid, buf)` reads NGUID (104..119) and EUI64 (120..127); marks `has_durable_id = false` when all zero so callers treat identity as ambiguous.

## 7. Reference `os.block.health` Service (`src/os/services/storage/block_health_service.spl`)
- Concurrent multi-disk registry supporting `Fixture`, `Hosted`, `LiveNvme`, and `Absent(reason)` providers.
- Handles bind `(device_id, provider_generation)`. `stage_and_upgrade_provider` requires `verdict_admits_native_execution(verdict)` and advances `provider_generation`, clearing cached readings; `rollback_provider` restores the prior provider kind and advances generation again so stale handles never cross generations.
