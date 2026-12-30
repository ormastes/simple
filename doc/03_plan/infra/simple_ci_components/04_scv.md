# SCV source snapshots, local client, and gateway implementation plan

**Proposed full implementation · 28 December 2026**  
[Report index](../simple_ci/00_report.md) · [Minimum workflow](../simple_ci/03_minimum.md) · [Shared contracts](../simple_ci/11_stdlib.md)

SCV supplies the exact bytes SCI will verify. A developer or Caret can validate a dirty worktree without creating a Git commit or pushing a temporary branch. The same source contract handles Git checks, SCV revisions, and GitHub merge groups. The local client remains available in the Simple SDK. Teams that need shared intake, object transfer, or GitHub mirroring can deploy the gateway separately.

## Refresh 2026-12-28 (release/1.0.0 @ 2224c8a5)

- All Simple work targets `release/1.0.0` and lands by PR. Source links keep the observed `76003171` pin; the baseline is `2224c8a5` (`src/compiler/80.driver/scv/compile_snapshot.spl:1`, unchanged between them).
- The record stays `CiSourceSnapshotV1`: `SourceSnapshotV1` has three definitions (`src/lib/common/source/contracts.spl:4`, `src/lib/common/source_change/contracts_v1.spl:47`, `src/compiler/10.frontend/source_view.spl:80`).
- `src/app/scv` is `phase1_frozen`, so CLI and gateway product changes go to `simple-caret-suite` (`doc/03_plan/infra/ecosystem_presentation/repo_split_caret_cohort_handoff_2026-12-16.sdn:28`; SDK prerequisite before standalone builds, line 49). Caret links stay pinned at `dc6bad2e`; Caret `main` is `c4916663`, which changes only `loopback_http_v1.spl` and its spec.
- The private external plan link is gone, and no SCV-authority cutover is claimed from it (`doc/03_plan/app/tools/scv_release_1_0_0_completion_master_plan_2026-11-29.md:1` is related reading only).
- CI records reuse the registered `worker_id` as `runner_id`, and `lease_epoch` means only the new per-attempt CI lease (`src/lib/common/contracts/orchestration/worker_auto_registration_v1.spl:36`).

## Baseline and ownership

The chosen baseline is `release/1.0.0` at `2224c8a5193`. Links use the observed [release `76003171f3fd`](https://github.com/ormastes/simple/tree/76003171f3fdf45ce708aab0aff2dc8dda1fa105) pin; no cited path changed between the two. This is a targeted source review. The referenced runtime tests and live services were not run for this plan.

| Existing owner and evidence | Implementation decision |
|---|---|
| The compiler-side [`compile_snapshot.spl`](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/compiler/80.driver/scv/compile_snapshot.spl) already freezes source under the build cache, and its header states there is no live-worktree fallback. Adjacent `store.spl`, `backend_git.spl`, `worktree_index.spl`, and `build_retention_store_v1.spl` provide byte storage, Git read queries, indexing, and guarded retention. | Extract shared manifest and materialization logic into the SDK and call it from the compiler-side owner. Keep the versioned client/library in the SDK. Keep the local `scv` CLI available; make its product changes in `simple-caret-suite`. Keep the compiler-owned snapshot format available to existing callers. |
| The Simple [handoff ledger](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/doc/03_plan/infra/ecosystem_presentation/repo_split_caret_cohort_handoff_2026-12-16.sdn) marks `src/app/scv` as `phase1_frozen`. It records the active app destination `ormastes/simple-caret-suite` and an SDK prerequisite before standalone builds. | Start service integration in the active app owner. Treat the proposed `ormastes/simple-scv` as a subsequent service handoff. Keep the released SDK independently installable and test the destination against that SDK before changing packaging or removing any legacy entry point. |
| At pinned Caret `dc6bad2e1a28` (`main` is now `c4916663aff2`), [`gateway_ci_boundary_v1.spl`](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/scv/gateway_ci_boundary_v1.spl) defines canonical SDN intake and receipts. Its companions already provide durable private intake, restore, loopback HTTP, direct subprocess execution, and signed CI claims. The [Caret gateway CI runner](https://github.com/ormastes/simple-caret-suite/blob/dc6bad2e1a28dc04e72829371354a3b6fba34654/src/app/scv/gateway_ci_runner_v1.spl) explicitly runs independently of Orchestrator. | Reuse its validation, storage, and compatibility readers. Route protected verification through SCI and Orchestrator. Keep direct execution as an explicitly labeled local development mode during transition. |
| [`db/ci_store.spl`](https://github.com/ormastes/simple/blob/76003171f3fdf45ce708aab0aff2dc8dda1fa105/src/app/scv/db/ci_store.spl) checks signed settlement, accepted Git bytes, and CAS closure before advancing discovery. The gateway already has a fenced publication queue. | Reuse readback before advancing projections. Keep existing Git/jj authority, GitHub merge rules, immutable topic refs, and queue semantics through CI adoption. Any later SCV-authority cutover needs its own reviewed plan. Related work: [SCV 1.0.0 completion plan](../../app/tools/scv_release_1_0_0_completion_master_plan_2026-11-29.md). |

## Source snapshot contract

Implement the capture, bounded codec, materialization, and client calls in Simple. Use the established Git adapter at the interoperability boundary and the existing digest implementation for integrity. Export `std.scv` from the SDK (short name; import by tier, see [11](../simple_ci/11_stdlib.md)). Place a compiler-specific adapter beside `src/compiler/80.driver/scv/compile_snapshot.spl` so the reusable library stays independent of the driver. Preserve Git and jj interoperability. The strict local snapshot path reads validated objects and files through Simple code without spawning a VCS subprocess. The public contract is `CiSourceSnapshotV1`. A canonical, versioned encoding contains the qualified repository identity, source kind, tree digest, policy for file selection, and the immutable base or revision fields below. `source_digest` is the digest of this encoding. Identity uses repository and relative content, independent of machine paths, timestamps, request IDs, and principals. Authorization belongs to the scoped operation and its recorded project/principal.

`CiSourceSnapshotV1` is new work, as is `std.scv`. It is separate from the three `SourceSnapshotV1` records. The ones in `common/source/contracts.spl` and `10.frontend/source_view.spl` hold one document's text for projection and parsing. The one in `common/source_change/contracts_v1.spl` is closest: it carries root digests, a save state and captured files for IDE, SCV and filesystem observation, but its header says its shape checks admit no immutable generation. Do not rename or widen any of the three. Open question: should SCV capture accept that record as a change hint?

| Source kind | Capture and verify |
|---|---|
| Git commit | Record the commit and tree object IDs with their algorithm. Resolve the exact commit before reading. Preserve bytes and modes from resolved objects. |
| Dirty worktree | Record the base or a typed empty base for a new repo, the canonical change manifest digest, and the effective tree digest. Capture final on-disk bytes for staged and unstaged tracked changes, plus explicitly selected untracked paths. Record deletions, binary entries, and mode changes. Present the exact inclusion list before upload. Use isolated capture without modifying the live index, refs, working files, or remotes. |
| SCV revision | Resolve the immutable revision and its root, then verify the reachable objects. Carry operation and logical change IDs as lookup metadata. Byte content and immutable revision identify the input. |
| Merge group | Resolve the provider's exact temporary commit plus target/base identity and ordered parent IDs. Verify against the provider branch and commit metadata. Request a fresh snapshot and job when that revision changes. An equal tree allows safe reuse of build artifacts under normal cache policy while the merge check remains bound to its own revision. |

Derive the tree digest from sorted, length-delimited relative paths, kinds, modes, sizes, and content digests. Preserve supported path spelling and reject invalid path encoding, duplicate or host-colliding entries, escaping links, special devices, unsupported submodule/LFS dependencies, and oversized closures with typed errors. Initially admit regular files and executable modes. Expand symlink and pinned dependency support only with byte-exact, cross-host tests. Dirty capture uses a stable enumeration and change detection across the read window. A racing write yields `source_changed` and a bounded retry or explicit recapture.

## Intake, restore, and evidence

```mermaid
flowchart TD
  A["Local disk, Git or SCV revision"] --> B["SCV client freezes manifest"]
  B --> C{"Tree stable and supported?"}
  C -->|"No"| D["Report path or request recapture"]
  C -->|"Yes"| E["Gateway authorizes closure"]
  E --> F{"Objects missing?"}
  F -->|"Yes"| G["Transfer bounded batch and verify"]
  G --> E
  F -->|"No"| H["Commit source admission"]
  H --> I["SCI binds source digest"]
  H --> J["Worker restores and checks tree"]
```

Expose capture, list missing objects, upload, finalize, and restore as a typed SDK facade. Use the same facade from the existing `scv` command, Caret, and SCI. For a first local pilot, the facade can read directly from a local SCV store. Add remote transfer to the existing authenticated gateway through negotiated capabilities, keeping `/scv/v2/ci` readable for older clients. Persist offline pending capture by source digest. Reconnect by checking server admission state first, then send only the missing closure or return the stored result. Report input, quota, authorization, source corruption, unsupported host, and retryable transport failures separately.

1. Submit the manifest and a scoped idempotency key. Return missing objects in bounded batches. Authorize every read and write by repository and principal, including references to already stored objects. Stream into an isolated temporary area, verify sizes and digests before atomic publish, and complete admission only after durable closure readback. Same key and bytes recover the original receipt. Changed bytes under the same key conflict.
2. Materialize into fresh scratch, using the existing bounds and no-follow filesystem primitives. Verify the complete tree before handing the frozen input to the worker. Stage incomplete uploads without exposing them to scheduling. Pin source closure through queued work, retries, and the configured evidence retention period. GC rechecks active pins before deletion.
3. Pass `source_digest` to SCI as the immutable input to `TaskGrantV1`. Orchestrator controls placement and fences the lease. In these records `runner_id` carries the registered `worker_id`, and `lease_epoch` is the per-attempt CI lease only; never compare it with pane or placement-memory epochs. Bind acceptance of `ExecutionReceiptV1` to `job_id`, `attempt_id`, `runner_id`, `runner_key_id`, `lease_epoch`, `grant_digest`, and `receipt_digest` under the common contract. SCI requests a signature over SSH. The signing server constructs and signs a verified result. Local-software and local-TPM evidence is advisory. A source receipt proves admission and bytes. An execution receipt establishes the recorded run and is verified by SCI before it can drive a protected check.
4. Store links from the source digest to authorized job, attempt, test IDs, policy version, and receipt references. Project those links into Bug/TODO and Caret via owner events. Protected workflow and tracker updates use SCI's verified verdict for the revision actually checked. Keep published GitHub topic state distinct from settlement and verified CI state.

## Delivery sequence and acceptance

| Phase | Changes and acceptance |
|---|---|
| P0 · SDK snapshot | Implement codec and local capture/replay, starting with clean Git, dirty Git, and native SCV. Golden vectors must match from independent checkouts and installed clients. The existing CLI, compiler snapshot, Git/jj adapter, and recovery/retention suites must pass. |
| P0 · Linux pilot | Connect local SDK capture to SCI. Private gateway intake follows in the central run (MIN-C). Exercise one loader bug with one test that reproduces on its known-bad revision, passes on the candidate, and records exact evidence after merge. Confirm the dirty run changed neither index nor refs. |
| P1 · Gateway and merge groups | Add resume, deduplication, exact merge-group source, lease fencing (needs the new per-attempt lease in [08](08_orchestrator.md)), and compatible gateway endpoints in `simple-caret-suite`. Demonstrate interrupted upload and restart, stale delivery and wrong-revision rejection, two-tenant ACLs, and a merge queue retry without a duplicate check or topic. |
| P2 · Standalone service | Publish compatible SDK and gateway packages, run both package generations against the same fixture store, then use the proposed `ormastes/simple-scv` service repository. Migrate with one writer, dual readers, owner checkpoint, and an independently restored backup. Roll back by fencing the destination and replaying any admitted journal tail. |

Extend `test/02_integration/app/scv_tree_agreement_spec.spl`, `scv_format_version_spec.spl`, `scv_build_retention_store_v1_spec.spl`, and the Caret gateway boundary, signed-CI, and HTTP system specs. Add missing object, corrupt bytes, mixed refs, unsupported format, interrupted writes, quota, lost acknowledgment, and case-collision fixtures. On Linux run an installed SDK and separate worker. Qualify Windows/macOS path behavior on their hosts. Record tested IDs and executed counts, digests of artifacts and packages, timing, and typed outcomes.

Make the schema additive and publish canonical vectors. Preserve legacy object IDs and decode known formats explicitly. Use a distinct record type for new snapshot metadata. Unknown protected formats pause scheduling, with read-only access to supported older objects. Measure cold/warm capture and restore time, bytes read and uploaded, p50/p95 latency, peak RSS, cache hits, and storage retained per project. For the pilot, require that warm submissions only upload missing objects and that peak memory stays bounded by configured batch size. Compare timing against the existing compile snapshot on fixed hardware before setting a release threshold.
