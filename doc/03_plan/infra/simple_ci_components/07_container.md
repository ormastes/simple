# Simple Container implementation plan for signed CI execution

**Proposed full implementation · 28 December 2026**  
[Report index](../simple_ci/00_report.md) · [Minimum workflow](../simple_ci/03_minimum.md) · [Shared contracts](../simple_ci/11_stdlib.md)

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

- **Central mode on Linux is blocked until the C0.5 tests pass.** SOSIX reports read confinement, network isolation, PID isolation and root remap as `no` (`src/lib/nogc_sync_mut/sosix/linux/containment_v1.spl:451-454`). It does have cgroup memory, PID and CPU limits, `cgroup.kill` and Landlock write confinement (`:446-450`). It creates no user or mount namespace.
- The pure runtime never asks for PID isolation or a new root (`src/lib/nogc_sync_mut/container/pure_runtime_v1.spl:202`). On Linux it therefore reports `native-sandbox`, not `native-container` (`src/lib/common/contracts/container/pure_backend_v1.spl:66-71`).
- New slice C0.5 adds these axes. We propose unprivileged user namespaces, not a privileged supervisor (`doc/04_architecture/platform/container/pure_simple_container.md:279`).
- C1 no longer assumes a separate UID or an existing buildrunner execution path (`src/app/buildrunner/remote_container_session_v3.spl:15-17` imports container contracts only).
- The baseline is release/1.0.0 at `2224c8a5`. The six cited code files match the observed commits byte for byte, so the old links stay. The private design link is replaced by the in-repo [detail design](../../../05_design/platform/container/simple_container_improvement.md) (its `:1-6`).

Simple Container maintainers own delivery. The first target is Linux x86-64 on a dedicated enrolled worker. The wire protocol is defined in [Minimum secure execution and signing](../simple_ci/03_minimum.md). General-purpose container sessions continue to use the existing SDK interfaces. Add the CI batch entry in the current Simple SDK and extract the hosted product to the proposed `ormastes/simple-container` only after the standalone package passes the same conformance suite. Keep shared contracts, SOSIX capabilities, and platform interfaces in `ormastes/simple`.

## Starting code and dependencies

The 2026-12-28 source audit pinned [main][main] and [release/1.0.0][release]. It inspected source without executing the providers. The chosen baseline is release/1.0.0 at `2224c8a5`. The prior [Simple Container improvement design][prior] and its [architecture](../../../04_architecture/platform/container/simple_container_improvement.md) propose private writable state, immutable storage reuse, explicit provider capabilities, and native isolation. release/1.0.0 contains a pure Simple runtime that composes SOSIX containment, the contained grant, a store-backed root, journaled lifecycle, and independent capability qualification. The SDK backend selector already rejects an unsupported isolation requirement. Extend those owners and share their provider probes with CI. [Pure runtime][runtime] · [Backend selection][selector]

The existing remote-build path freezes host-signed evidence against task, policy, plan and typed exit status. It is a reference for validation and migration of existing build callers. CI should adapt observed completion into the new receipt using [03_minimum.md](../simple_ci/03_minimum.md), with distinct authorization and receipt roles. Reuse the immutable store's verify-before-publication, no-replace installation, and retention pins. Reuse the root materializer's selected view and cleanup path. Keep legacy SCV content IDs readable. [Remote build evidence][remote] · [Immutable store][store] · [Root materializer][rootfs]

## Batch execution and trust boundaries

The CI controller sends a `TaskGrantV1` after Orchestrator has acquired a lease for an enrolled worker. On that worker a protected Simple supervisor verifies the grant against the pinned SCI authorization trust root, its current assignment, `job_id`, `attempt_id`, `runner_id`, `runner_key_id`, `lease_epoch`, expiry and policy. It resolves the exact source manifest, runtime/image, toolchain, test harness, build arguments, resource profile and allowed outputs before launch. Bind `grant_digest` to the attempt journal before spawning. Pass an authenticated typed argv and a bounded, explicit environment through the SDK execution path. Provider selection is restricted to the class granted by policy and independently qualified by a trusted monitor.

The supervisor runs outside the task's namespaces and owns process handles, resource accounting, workspace custody, output collection and the independently enrolled receipt identity. The task gets private scratch, digest-verified read-only source and toolchain views, and a bounded output directory. Default to no network. Required network access becomes a policy-specific provider profile and must pass separate tests. The task environment carries no signing or enrollment credentials, developer home, agent sockets, controller service handles, or host runtime sockets. Avoid launch exposure until the namespace, credential, filesystem, cgroup and network setup is complete. On a host that cannot enforce a requested capability, refuse admission and surface the failed probe.

Implement the Linux default using pure Simple orchestration and native kernel support through SOSIX. Reuse the SDK's fresh-workload binding and observation seams. Enforce CPU, memory and PID budgets over the owned cgroup; this exists today. User, PID, mount and network isolation, protected host reads, root remap and dropping of surplus credentials and capabilities are new work (slice C0.5). Until then SOSIX refuses `network: "none"`, `private_pids` and `root_dir` before any child starts (`src/lib/common/contracts/sosix/containment_v1.spl:185-189`), so "default to no network" cannot be met on Linux. Bind filesystem reads using directory handles and verified traversal. Share only immutable lower objects. A dedicated VM or isolated fleet host is the trust boundary when adversarial host-root is in scope. Compare providers in conformance testing before admitting them to the same central trust class. [Linux native dispatch][native]

**Proposed Linux design: unprivileged user namespaces.** The supervisor stays unprivileged. The launcher creates a user namespace, then mount, PID and network namespaces, pivots into a root that holds only the declared views, and drops capabilities before `execve`. This keeps the SOSIX `unprivileged: yes` contract and matches the Linux column of the [pure container architecture](../../../04_architecture/platform/container/pure_simple_container.md) (section 4.2). The trade-off is a host precondition: the kernel and security policy must allow unprivileged user namespaces and cgroup delegation. Some Ubuntu hosts restrict this through AppArmor (`src/runtime/runtime_process.c:4251-4263`). Enrollment must probe it and refuse the host. A privileged supervisor would work on more hosts, but it puts a root process in the trusted base, needs `unprivileged: no`, and changes the reported client authority. There is no silent fallback between the two.

Two existing pieces help but do not close the gap. The browser renderer already enters user and network namespaces in C (`src/runtime/runtime_process.c:4242-4299`); it is not wired into SOSIX containment and has no PID or mount namespace. A rootless Podman adapter is the second Linux backend candidate and passes private PID, network and capability-drop flags (`src/lib/nogc_async_mut/container/backend_select_v1.spl:54-61`, `src/lib/nogc_async_mut/container/providers/linux/oci_runtime_v1.spl:2616-2630`). Use it for comparison. It is not qualified for central CI here.

The supervisor freezes the output view after descendant exit, builds the artifact and test-evidence manifests, and publishes verified content by digest. It captures typed terminal status, monotonic duration, actual provider and runtime identity, resource observations and bounded log references. It seals `ExecutionReceiptV1` using the supervisor's independently enrolled receipt identity and sends it through the authenticated worker-to-controller path. The receipt binds the same job, attempt, runner and epoch plus `grant_digest`. The controller computes and persists `receipt_digest` over the representation defined by the shared contract. Stdout, trace strings, application-supplied JUnit files and agent notes are task data. Required test evidence must come from the pinned harness and be interpreted by CI policy. A successful process exit alone is insufficient. The worker never reaches the central KMS signing host. Only the CI server uses its restricted SSH signing route.

Central mode permits protected use when controller policy accepts the evidence. On Linux, central mode is blocked until the C0.5 acceptance tests pass: the controller must refuse every Linux grant for protected use before then. Mode 1A uses a local software identity for advisory runs. Mode 1B can bind a local identity to a TPM and report verifier-checked platform measurements, and its runs remain advisory. Keep the mode in the grant and the execution evidence, with no implicit conversion or fallback. These providers reuse the execution pipeline and expose their differing host qualifications.

## Output custody on the execution host

```mermaid
flowchart TD
  A["Supervisor verifies inputs"] --> B["Read-only source and toolchain"]
  B --> C["Fresh container"]
  C --> D["Private scratch and writable output"]
  D --> E{"All writers stopped?"}
  E -->|"No"| F["Stop descendants or quarantine"]
  E -->|"Yes"| G["Freeze output and revoke writes"]
  G --> H["Read-only collector validates bytes"]
  H --> I["Immutable evidence store"]
  I --> J["Supervisor signs receipt with runner key"]
```

The mounted result view for collection is created after completion. A read-only view alone cannot prevent an active writer on another mount from changing the underlying files. Bind the collector to the sealed snapshot identity and fail if the provider cannot establish exclusive custody. A failed cleanup marks that worker unavailable until reconciliation proves a clean state.

## Implementation slices and acceptance

| Slice | Implementation | Evidence required to merge |
|---|---|---|
| C0. ABI and inventory | Map supervisor inputs to the shared contract and existing typed SDK operations. Inventory working Linux host capabilities through the independent qualification path. Extend the same bounded codecs and state-owner conventions. | Shared grant/receipt fixtures agree byte-for-byte with SCI. Invalid, expired, mismatched and wrong-mode grants fail before reserving workspace or spawning. |
| C0.5. Linux isolation axes (new) | Add user, mount, PID and network namespaces, root remap, read confinement and capability drop to Linux SOSIX containment. Make the pure runtime request them. Add qualify canaries for each new axis; today qualify has none and runs with `network: "host"`. Put the setup in a Simple or runtime launcher, not in more of the embedded Python script. Require these axes explicitly at admission: the v1 capability report has no network or PID field. | Each test runs **inside the job** and has a positive control outside it in the same run. The job cannot read a planted host secret or the supervisor key path. It cannot connect to a host loopback listener or an external address. It cannot see or signal a host process. Its root holds only the declared views. It has a mapped user namespace, no capabilities and no-new-privileges. A host that forbids user namespaces is refused before start. The launch also passes on a host with no `python3`, and a process trace shows no Python. Passing all of these removes the isolation blocker. Central mode still needs the other prerequisites in [03](../simple_ci/03_minimum.md). |
| C1. Linux run | Compose pure runtime, cgroups, immutable lower and private upper, bounded I/O and typed status, on top of C0.5. Wire buildrunner to this path for payload execution (new; it has no call into the pure runtime today). Capture baseline timings on a pinned worker image. | A clean headless run uses the job's own user namespace identity, target toolchain and trusted pinned test harness. Resource budgets include descendants. The C0.5 inside-job tests still pass, and work cannot mutate protected input views. |
| C2. Seal completion | Collect output using retained directory handles. Accept policy-declared regular files and archive formats with bounded sizes, streaming hashes and validated paths. Pin staged objects, publish once, then commit the receipt journal. | Truncated logs, missing required outputs, uncertain process settlement, invalid artifact paths, and corrupted bytes cannot produce a passing receipt. Controller verifies from the sealed object and shared fixtures. |
| C3. Recovery and rollout | Reconcile partial launch, reap the owned process group, release mounts, and quarantine unowned state. Equip the supervisor with receipt retransmission, graceful drain and metrics. Stage the standalone package after SDK qualification. | Kill the supervisor at launch, sealing, journal commit and transport boundaries. Prove one observable execution, idempotent same-byte receipt retransmission and zero deletion of foreign paths, and zero leftover owned resources. |

Against the prior design phases: C0 matches Phase 0 (truthful capabilities). C0.5 and C1 are the Linux part of Phase 2 (real isolation, limits and cleanup). C2 reuses the Phase 1 store. Other operating systems stay in Phase 4.

Owner decision, 2026-12-29: the receipt key gets its own host user, and the workload must never run under that UID. A single-entry user mapping keeps the supervisor's host UID, so the mount namespace alone is not enough. Enrollment provisions the separate UID.

Open question:

- The current Linux launcher needs a host Python (`src/lib/nogc_sync_mut/sosix/linux/containment_v1.spl:238-294`, `:433`). Does the replacement use `linux_process_owner`, as the architecture table says?

## Failure, operations and performance

Journal launch intent before the external effect and settle using the provider-owned handle. At restart reconcile observed state before deciding whether to stop, resume sealing, or mark the attempt uncertain. Never recreate a workload under an existing attempt identity. On cancellation stop the owned cgroup or provider job, confirm exit, and reconcile mounts before eligibility for cleanup. Preserve pinned evidence during retries and GC. Publish exact duplicate receipts idempotently. A conflicting second receipt is an integrity incident. Missing evidence or expired leases cannot produce a pass. Distinguish preflight refusal, provider fault, infrastructure loss, timeout, canceled, nonzero exit and policy denial. Expose structured status to SCI with bounded diagnostic detail and no secrets in public logs.

Instrument setup, root materialization, launch, execution, sealing and teardown separately. Limit mutable caches to the job or explicit trust domain. A cache hit can restore verified inputs only. It carries no authority to reuse a protected check result. Record CPU, peak charged memory, output bytes, limit hits, cache reuse, residue counts and rejection reasons. Benchmark empty and representative builds cold and warm at 1, 4 and 16 concurrent jobs. Record the SDK digest, worker kernel, backend profile and cache state. Initial engineering targets on the pinned Linux worker are warm setup p95 at most 1 s excluding queue and payload, and no more than a 10% p95 runtime regression for representative builds relative to the same enforcing backend. Report unmeasured or missed targets. Stream artifact hashing and logs through bounded buffers, reuse verified shared lower pages when supported, and measure materialized bytes separately from page sharing.

Port the same contract to FreeBSD jails, Windows native containment and SimpleOS via independently qualified provider profiles. Treat macOS native isolation and its descendant resource limits as capability-specific until proven. Existing sockets, lifecycle models, or process-launch probes establish only the properties actually observed. Scope phase one to Linux x86-64. Make additional OS targets eligible through the same acceptance suite, with a documented refusal reason for unsupported enforcement.

[main]: https://github.com/ormastes/simple/tree/78d25402a210915734e5de95eb9716e36477f660
[release]: https://github.com/ormastes/simple/tree/76003171f3fdf45ce708aab0aff2dc8dda1fa105
[prior]: ../../../05_design/platform/container/simple_container_improvement.md
[runtime]: https://github.com/ormastes/simple/blob/78d25402a210915734e5de95eb9716e36477f660/src/lib/nogc_sync_mut/container/pure_runtime_v1.spl
[selector]: https://github.com/ormastes/simple/blob/78d25402a210915734e5de95eb9716e36477f660/src/lib/nogc_async_mut/container/backend_select_v1.spl
[native]: https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/lib/nogc_sync_mut/container/machine_fresh_workload_native_dispatch_v3.spl
[remote]: https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/app/buildrunner/remote_container_evidence_v3.spl
[store]: https://github.com/ormastes/simple/blob/78d25402a210915734e5de95eb9716e36477f660/src/lib/nogc_sync_mut/storage/immutable_store_v1.spl
[rootfs]: https://github.com/ormastes/simple/blob/78d25402a210915734e5de95eb9716e36477f660/src/lib/nogc_sync_mut/storage/rootfs_materialize_v1.spl
