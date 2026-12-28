# Simple Orchestrator implementation plan for SCI

**Proposed full implementation · 28 December 2026**  
[Report index](../simple_ci/00_report.md) · [Minimum workflow](../simple_ci/03_minimum.md) · [Shared contracts](../simple_ci/11_stdlib.md)

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

Baseline is now `2224c8a5193016deaadd177a6196498c888e0f89`; links keep the observed pins. Paths under `src/app/orchestrator` are a frozen copy on release; product work lands in Caret Suite. SDK work under `src/lib` targets `release/1.0.0` by PR.

- The per-attempt lease is new, so it is its own slice, O1b. The existing `lease_epoch` fences an agent terminal pane, not a job attempt (`src/lib/nogc_sync_mut/orchestration/host_linux_service_agent_v4.spl:1629-1640,1674`).
- Runner enrollment is an extension, slice O1a. The signed host binding has six fields and no runner ID, runner key, resources or scope (`src/lib/nogc_sync_mut/io/host_enrollment_v1.spl:19-25`). The Linux binding adds host, scope and CPU/memory (`src/lib/common/contracts/orchestration/host_linux_service_enrollment_v3.spl:13-27`). Worker registration already has one-use grants (`src/lib/common/contracts/orchestration/worker_auto_registration_v1.spl:34-46`), and boot, drain and revoke handling (`src/lib/nogc_sync_mut/orchestration/worker_auto_registry_v1.spl:135-184,277-292`).
- Heartbeats reuse the existing 15 s interval, 45 s stale limit and 60 s placement lease, replacing the earlier 10/30/60 s targets (`src/lib/common/contracts/orchestration/worker_auto_registration_v1.spl:11-13`).
- CI work arrives as Jobs expanded from `PipelineV1`; there is no second scheduler or second Job type (`src/lib/common/contracts/orchestration/ci_v1.spl:3-6,215-221`). `runner_id` is the registered `worker_id`.
- The dispatch owner is a Local Controller client (`src/lib/nogc_sync_mut/orchestration/controller_dispatch_owner_v3.spl:1-2`). Placement planning reserves nothing (`src/lib/nogc_sync_mut/orchestration/workload_store_v1.spl:395-402`).
- The gateway states and enforces the local policy (`src/app/orchestrator/controller_gateway_v1.spl:1-2,335-344`). SSH transport is a separate file that runs a pinned external `ssh` binary (`src/app/orchestrator/server_ssh_transport_v1.spl:23-29,82-83`).
- The private plan link is gone. Its replacement does not define the old targets, so they are stated as this plan's own (`doc/03_plan/release/1.0.0/caret_suite_tui_and_container_orchestrator_carbon_review_replan_2026-12-14.md:1-10`).

`ormastes/simple-caret-suite/src/app/orchestrator` owns the current product. The first deployment uses two enrolled Linux runners with a single controller. The wire protocol is defined in [Minimum secure execution and signing](../simple_ci/03_minimum.md). Implement the product changes in Caret Suite first. The proposed `ormastes/simple-orchestrator` repository becomes authoritative only after moving the pinned product package and qualifying both CLI and Caret consumers. Shared contracts and reusable execution, storage and provider interfaces belong to `ormastes/simple`.

## Starting code and ownership

The release [ownership map][ownership] assigns Orchestrator to the standalone Caret Suite repository. The monorepo [main][main] and [release/1.0.0][release] both contain compatibility copies. The live product source audit used [Caret Suite main][caret]. This plan requires explicit inventory, enrolled workers, bounded reservations, ownership and split-host validation. The first SCI integration adds one interlocked SCI attempt and Orchestrator lease. The in-repo [Caret Suite and orchestrator replan][prior] is related context only; it does not define these requirements. The scope is a source audit and implementation proposal.

Caret's existing [controller gateway][gateway] treats SSH as authenticated carriage and lets locally installed policy select the domain; it admits only the configured controller and allowed actions. The [SSH transport][transport] starts a digest-pinned OpenSSH client with strict host-key checking against `gateway-stdio-v1`. Caret's [remote-run settlement][settle] already leaves an ambiguous unsigned outcome nonterminal, accepts success through verified evidence and prevents overwriting committed terminal results. Reuse those boundaries along with the current enrollment, remote-run and observation commands.

In the SDK, adapt the current [capacity owner][capacity] and [workload store][workload] as the reservation, placement and persistence foundation. The [dispatch owner][dispatch] is the Local Controller's dispatch client, not a scheduler. The workload store's placement planner is a read-only proposal, so atomic select-and-lease is new work. The capacity owner assumes authenticated input, and the workload store documents process-crash durability. Qualify host-crash durability before promising it. The shared [orchestration CI contract](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/lib/common/contracts/orchestration/ci_v1.spl) defines `PipelineV1` and `JobV1` and states that CI gets no second scheduler. CI work arrives as Jobs that `expand_pipeline` produces from a `PipelineV1`. Orchestrator places and leases those Jobs; it adds no second Job or Pipeline type and no second scheduler. Public CLI, product API and interactive Caret flows retain their existing semantics.

The SDK already has [automatic worker registration][auto-registry] with its [wire contract][auto-contract]. A one-use, expiring grant names the worker, expected host key fingerprint and controller generation. The registry records boot ID, capabilities, reservations, drain and revoke, saves atomically with mode 0600, and uses a 15 s heartbeat, 45 s stale limit and 60 s placement lease. Caret Suite carries it over its `worker-channel-v1` SSH gateway ([channel][auto-channel]; this file is not in the release copy). The older Caret [worker inventory][workers] registers workers with a token over framed TCP and probes them ([session service][session]), with a 60 s stale limit and a 300 s placement expiry. Neither gives a runner a separate receipt signing identity, so a registry entry alone never makes a runner eligible for protected CI. The older inventory is not an SCI enrollment path.

## Placement, leases and grant handoff

SCI owns candidate selection, test and risk policy, the authoritative `TaskGrantV1` and final decision. Orchestrator owns enrolled runner identity, placement, capacity, the renewable lease, observed lifecycle and reconciliation. Simple Container supplies execution and the independently authenticated supervisor evidence. Keep policy and coordination in Simple. Use established SDK trust, journal, native provider, digest and SSH interfaces. Signing-host access is exclusive to the CI server through its restricted SSH route. Reused product SSH routes address enrolled runner services under a different identity and policy.

1. The controller starts from an explicitly approved host entry with a pinned transport identity. Enroll the runner and its separate receipt identity, recording stable `runner_id`, current `runner_key_id`, boot identity, qualified provider capability generation, available resources and ownership scope. No existing record holds all of these. Start from the [worker registration grant][auto-contract], which already binds worker ID (`runner_id` is the CI wire name for this registered `worker_id`, not a second identity), expected host key fingerprint and controller generation; the registry records boot ID when the worker connects. Take `physical_host_id`, `service_scope_id` and CPU/memory from the [Linux service enrollment][linux-enroll]; [SDK enrollment][enroll] supplies signed host authorization. New in O1a: the receipt key ID, a capability generation, the mapping from that worker ID to `physical_host_id`, and a signature over the whole runner record (the registry itself checks no signature). Do not change already signed binding bytes. Compare advertised claims with controller policy and independent qualification. Changed transport identity, rotated key and observed boot change are separate events. Drain and re-enroll or requalify as appropriate. Inventory aliases, UI labels and self-advertised capabilities alone confer no scheduling eligibility.
2. Resolve the SCI candidate to an immutable source and policy identity. Filter by requested target, qualification, pinned provider/image, capacity, isolation, trust mode and project quota. Prefer locality or shorter estimated queue time among eligible runners. Select and atomically lease the nominated runner (new work, O1b) **before** SCI constructs the signed grant. Persist the tuple `job_id`, `attempt_id`, `runner_id`, `runner_key_id`, `lease_epoch`, expiry, capacity and pending grant state under the single writer. On retries a fresh attempt receives its own identity and lease epoch. An exact resubmission of the same intent returns the existing lease or state.
3. SCI signs a grant bound to that exact lease. Attach `grant_digest` in a compare-and-set transition that requires the still-current tuple and a valid grant. Publish dispatch intent durably before remote send. Recheck revocation and expiry before the supervisor can spawn. The runner accepts only its enrolled identity, current epoch and exact grant. A lost acknowledgment triggers readback or replay of the same dispatch identity, never a new launch under that identity. Record controller deployment generation internally to fence an obsolete writer across leadership changes.
4. The container supervisor seals and authenticates `ExecutionReceiptV1` over its independent credential. It is the signed, grant-bound envelope; the local unsigned `JobReceiptV1` and `RunReceiptV1` records stay its source. Orchestrator relays the original envelope and object references, with its own transport identity separate from the evidence identity. The controller verifies the enrolled receipt signer, `grant_digest`, `lease_epoch`, assignment and evidence before considering settlement. Record `receipt_digest` and the grant association in the verified result projection. Exact replay is idempotent. A conflicting receipt or reused attempt binding is quarantined and referred to SCI. Completion requires independent evidence, so an Orchestrator status or unsigned worker string never becomes a verified CI pass.
5. Send authenticated cancel, renew and drain through owner-mediated channels. Lease renew is new (O1b). Worker drain exists in the registration registry, but its effect on an SCI lease is new. Runner renewals extend only the matching live reservation within the granted duration. A partition suspends new dispatches to that runner and does not authorize replacement of an existing writer. A stale result can be retained for diagnosis without satisfying the current required gate. After reconnect, reconcile owned process and workspace state before releasing capacity or admitting a retry.

### How the attempt lease relates to existing fences

In CI records, `lease_epoch` means only the new per-attempt CI lease. It adds to these checks and replaces none:

| Existing fence | What it stops | Relation to the attempt lease |
|---|---|---|
| Worker `controller_generation` and 60 s placement lease ([registry][auto-registry]) | Registration under an old controller, and placement on a silent worker | Eligibility preconditions only. Neither is an attempt lease. O1b decides how the generation maps to `controller_epoch` |
| `controller_epoch` ([assignment commit](https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/lib/nogc_sync_mut/orchestration/assignment_commit_v1.spl#L32-L33)) | A stale controller generation | Must match; serves as the controller deployment generation unless O1b finds it unfit |
| Host `boot_id` and `provider_generation` ([capacity owner][capacity]) | Reservations from an earlier boot or provider | A mismatch invalidates the lease; the reservation stays charged until reconciled |
| `revocation_epoch` in grant authorization | A revoked authority | Checked at grant bind, dispatch and spawn |
| Journal writer lease | A second writer of the journal | All lease transitions go through this one writer |
| Agent pane `lease_epoch` | Stale terminal pane I/O | Unrelated. Never compare it with the attempt lease |
| Placement-memory `lease_epoch` (`src/lib/common/compute/placement_contracts`, `src/lib/common/structural/placement`) | Stale memory placement handles | Unrelated. Never compare it with the attempt lease |

The helper reservation lease, `HostHelperLeaseV1` (`src/lib/nogc_sync_mut/orchestration/host_helper_owner_v1.spl:32-44`), carries a deadline and no epoch. It is not the attempt lease either.

Open (O1b): whether the lease extends `HostReservationV1`, and whether `lease_epoch` reuses its `assignment_generation` or is a separate counter.

## Signed settlement and recovery

```mermaid
sequenceDiagram
    participant C as SCI
    participant O as Orchestrator
    participant W as Worker supervisor
    participant J as Lease journal
    C->>O: Reserve eligible host
    O->>J: Commit assignment and epoch
    O-->>C: Enrolled runner, key and epoch
    C->>O: Signed grant for this assignment
    O->>J: Bind grant digest before dispatch
    O->>W: Deliver original authorized grant
    W-->>O: Signed execution receipt
    O->>J: Confirm current epoch and commit settlement
    O-->>C: Signed settlement and original receipt
```

After receipt verification, atomically select one terminal observation for the live assignment. Construct `SettlementV1` using the [shared contract](../simple_ci/11_stdlib.md) and the controller's dedicated settlement key. Journal the signed result before exposure. Recover a committed observation that lacks a completed signature through its recorded intent. Concurrency, restart and lease renewal cannot replace that observation. Quarantine contradictory evidence and notify SCI if an already published decision needs review.

## Persistence and recovery

Extend the SDK controller's operation journal owner with internal lease/grant association and receipt observation projections. Keep the product API stable. The controller owns an indexed view by job/attempt, runner, and expiry. Expiration uses controller-authoritative time, with worker monotonic time for local runtime limits. Commit a transition before acknowledging it. Perform remote calls outside the journal writer and reconcile idempotently afterward. Use durable journal write and publication semantics appropriate to the deployment. Recover by restoring the active lease and last dispatch record, and reconciling through live or retained state. A timeout leaves launch status uncertain. Keep current attempt fencing across restart, including after recovering a controller backup.

Track the difference between reserved, issued, dispatched, acknowledged, running, receipt observed and verified or settled. Receipt observation can precede controller readback. Retain late verified evidence for diagnosis, with policy explicitly deciding whether it is still eligible for that attempt. A deadline does not erase evidence or authorize a prior epoch. Use a single active writer initially. High availability is a separate qualification of exclusive leadership, durable epoch advancement and failover under a split network.

## Implementation and release gates

| Slice | Work | Evidence required to merge |
|---|---|---|
| O0. Adopt existing owners | Pin Caret and SDK revisions. Verify the installed CLI, discovery, owner journal and old remote-run path. Register shared CI fixture codecs from the minimum plan. | Legacy CLI enters the same owner. SDK and product agree on fixtures for malformed inputs, duplicates, expiry and status. |
| O1a. Runner enrollment (extends worker registration; blocks O1b and O2) | Extend the SDK worker registration with the signed runner record: receipt key ID, host mapping, capability generation, resources and scope. Reuse its grant, drain and revoke. | Two installed runners advertise distinct keys. A changed transport identity, rotated key or new boot is refused until re-enrolled or requalified (today a new boot rejoins automatically). A consumed or expired grant, a revoked worker and stale capabilities are refused. A runner record with a missing or bad signature is refused. Existing enrollment bytes still verify. |
| O1b. Attempt lease (new; blocks O2 and O3) | Add atomic select-and-reserve, lease epoch, expiry, renew and per-attempt fencing. Add explicit reason codes to placement outcomes. | Concurrent attempts cannot exceed quota or reserve the same exclusive resource. A stale epoch or a mismatched controller or host fence is refused. Exact resubmission returns the same lease, also after controller restart. Renew extends only the matching live lease, never past the granted duration and never an expired one. |
| O2. SCI handoff | Exercise lease-before-grant, one-time digest binding, exact-match dispatch and supervisor receipt verification on a second host. Use the same installed command, with no test bypass. | Verify recovery after a lost dispatch acknowledgment, an identical receipt replay, a conflicting receipt, and cancellation or expiry during delayed delivery. |
| O3. Ship and recover | Qualify bounded reconciliation, controller restart, drain/rotate, package migration, cancellation and load. Replay journals and compare projections with original observations. | Old Caret behavior and new SCI batch behavior both pass. Clean cross-repo install pins the SDK and needs no legacy source fallback before ownership moves. |

Proposed engineering targets for the pinned controller are p95 placement plus durable reservation under 100 ms at 32 concurrent requests and two eligible runners, and no duplicate execution when recovering a lost acknowledgment. Benchmark canceled, expired and retried workloads separately from healthy requests. Use the existing worker registration constants: 15-second heartbeat interval, 45-second stale limit and 60-second placement lease. Do not add a second set. Measure them against observed latency before proposing a change. Report queue age, capacity, lease churn, stale epochs, runner health, receipt replays/conflicts, time in state and recovery outcomes with project-safe identifiers. Bound heartbeat fan-in and reconcile only changed or overdue jobs.

Central mode uses the enrolled fleet by default. On Linux it needs, in order: the isolation axes of [07 C0.5](07_container.md), removal of the embedded Python launcher from `sosix/linux/containment_v1.spl`, this per-attempt lease (O1b), the [`ssecd` broker daemon, token exchange and permit route](09_ssso.md), then the hosted SSH extraction and fixed-command server ([11](../simple_ci/11_stdlib.md), [10](10_kms.md)). The same request path can select local-software 1A or local-TPM 1B advisory qualification explicitly. KMS unavailability leaves central work pending or failed visibly. Keep Windows, FreeBSD, macOS and SimpleOS capabilities granular and disabled for protected CI until their native enforcement, credential custody and recovery pass the same cross-host tests.

[main]: https://github.com/ormastes/simple/tree/78d25402a210915734e5de95eb9716e36477f660
[release]: https://github.com/ormastes/simple/tree/76003171f3fdf45ce708aab0aff2dc8dda1fa105
[ownership]: https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/doc/03_plan/infra/ecosystem_presentation/repository_ownership.md
[caret]: https://github.com/ormastes/simple-caret-suite/tree/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/orchestrator
[prior]: ../../release/1.0.0/caret_suite_tui_and_container_orchestrator_carbon_review_replan_2026-12-14.md
[gateway]: https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/orchestrator/controller_gateway_v1.spl
[settle]: https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/orchestrator/remote_run_settle_v1.spl
[transport]: https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/orchestrator/server_ssh_transport_v1.spl
[auto-contract]: https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/lib/common/contracts/orchestration/worker_auto_registration_v1.spl
[auto-registry]: https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/lib/nogc_sync_mut/orchestration/worker_auto_registry_v1.spl
[auto-channel]: https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/orchestrator/worker_auto_channel_v1.spl
[workers]: https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/orchestrator/caret_worker_dispatch_v1.spl
[session]: https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/orchestrator/caret_session_service_v1.spl
[capacity]: https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/orchestration/host_capacity_owner_v1.spl
[dispatch]: https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/orchestration/controller_dispatch_owner_v3.spl
[workload]: https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/orchestration/workload_store_v1.spl
[enroll]: https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/io/host_enrollment_v1.spl
[linux-enroll]: https://github.com/ormastes/simple/blob/2224c8a5193016deaadd177a6196498c888e0f89/src/lib/common/contracts/orchestration/host_linux_service_enrollment_v3.spl
