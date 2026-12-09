# SCV queue design

Stable job identity = SHA-256 of domain-separated repository, principal and
request ID. The queue references the exact outbox digest, derived topic,
expected base OID and candidate OID. Enqueue checks granted preparation
through the current publisher's durable readback owner and uses CAS.

States: queued, lease_publish, reconcile, lease_reconcile, published,
conflict, base_conflict, denied, paused, paused_unknown. Lease expiration always yields
reconcile (or paused_unknown at attempt limit); a prewrite retry may
reschedule only a publish lease whose owner has proved no mutation was
attempted. An uncertain outcome always requires reconciliation. A read-only
definitive absence can reschedule publication. Published/conflict require
matching/different candidate OID and a durable observation digest.

Queue selection favors the lexicographically next eligible repository after
the last successful claim, wrapping to the lowest; first eligible job in
that repository wins. Active leases per repository are bounded by host
policy. A distinct request cannot occupy an already recorded topic ref.
Every claim increments the fence and attempt count. Completion requires
same owner, fence and unexpired deadline. Clock values are explicit inputs,
not hidden environment reads.

The codec accepts only canonical SDN and exact field sets; load rejects
malformed, oversized, duplicate or inconsistent entries. The store uses the
existing atomic generation compare-and-publish and readback, with a strict
current-head test under the SJ writer lease before any replay acknowledgement.
An identical stale claim cannot grant a second dispatch lease. Local no-op
enqueue returns the current identity. Only committed leases may be dispatched.


The worker is a single tick, not an unbounded retry loop. A trusted host
resolver selects the current policy from the persisted repository/principal.
Reconstruction verifies the exact envelope and gateway purpose marker.
The transport's existing admission callback reads the current durable
lease immediately before network operations, and denies local SJ writer
overlap. This bounded read (at most 64 jobs) is the required fence check,
not a polling/retry loop. Reconciliation uses only the authenticated
read port; known publication and base/topic conflicts reuse the topic
owner's existing observation. Each observation has a fence-bound immutable
receipt, then completion advances the current queue head through strict CAS.

### Reviewed worker completion boundaries

Astra's review identified a stale-clock completion gap, a restore quota
mismatch, ambiguous absence, and an omitted reconciliation grant. The
completion now samples the host clock after observation persistence and checks
it again under the existing SJ writer, after immutable object/directory sync, staging and syncing the new HEAD,
validating its destination, and immediately before atomic replacement. An expired guard rejects without
advancing HEAD. Any orphan immutable object is not an admitted transition.

The restore decoder shares the settlement journal's 1,024-file bound; the
256-file limit belongs to the HTTP request decoder. It still checks the
immutable outbox byte limit and exact canonical candidate identity. Dedicated
reconciliation requires both current topic and reconciliation grants; denial
pauses unknown work before any provider access.

The live topic view uses a Contents-read matching-ref request bracketed by
the two numeric-repository identity reads, keeping the three-call view budget.
Only a validated HTTP 200 response array lacking the exact selector proves
absence; a 404, malformed response, duplicate exact selector or oversized
result remains unknown. Prefix-matched refs do not count as the exact ref.
See [GitHub list matching references](https://docs.github.com/en/rest/git/refs?apiVersion=2022-11-28#list-matching-references).
The guarded create remains the only remote mutation path.

Regression inputs exercise an expired clock during local HEAD publication,
257 admitted files, revoked reconciliation grant with zero provider calls, and
matching-ref reply decoding. Installed execution and live qualification remain
pending.

### Authenticated admission surface

The existing V2 publish route additionally accepts method `topic-enqueue`,
selected by `scv gateway publish enqueue`. It requires the same authenticated
topic-publish grant and exact repository/principal/candidate binding. The
request is not a new mutable job payload: it must match the already durable
gateway preparation envelope and its digest. The server opens the queue,
commits under strict CAS, and reopens/returns the job identity. The bounded
V2 HTTP transport accepts status 200; the SDN body states the durable queue
state, job key, topic ref, content digest and `publication: not_acceptance`.
It never performs a provider request or Git mutation. A queue-full response
is 429; a CAS/conflicting identity is 409. Retrying the same admitted operation
returns the same logical job.

The existing synchronous publish command remains unchanged until its callers
explicitly migrate; queue acceptance is intentionally not reported as a
published branch. The host worker scheduler, operator replay and remote
qualification still remain open.

The enqueue client validates version, state, publication, repository, request,
candidate/base OIDs, content digest and the derived job key/topic against the
authenticated reply's principal before reporting success. A malformed or
unbound acknowledgement is not a success. A failed store readback or
post-publication sync/release may already have exposed HEAD; the service
reports 503 `admission_unknown`. A lost, malformed or ambiguous response
requires retry of the same request identity and digest rather than a new job.
Negative host clock samples reject before queue mutation. The loopback
client-response and server clock/error classification tests are independent
of a live GitHub deployment.

### Separate host worker role and read-only inspection

The existing SCV gateway CLI now routes `publish queue-status --config`
and `publish queue-tick --config --worker-id` to the host-only queue command
owner. The operator-selected trusted config supplies repository, principal,
grant, exactly admitted source/outbox roots and canonical remote; no request
may select host credentials. The tick is one bounded operation with
validated lease/retry/concurrency limits, suitable for a separately supervised
host process. No HTTP route invokes the worker. The current host config is
reloaded for every tick; revocations apply to subsequent ticks and the
existing durable lease gates every provider action.

The single-binding host worker may claim or expire only jobs within its
configured repository/principal, while all live leases in a repository
consume its concurrency budget. This prevents a different principal's worker
from denying or changing unrelated work. The multi-binding core remains
available for a trusted multi-repository resolver. Status exposes only that
binding's jobs, pending count, and oldest pending age computed from the
durable initial admission timestamp (not the latest retry timestamp).
A backward clock sample fails the status calculation. Wire v2 adds `admitted_at`. The strict decoder accepts canonical v1 bytes and
revalidates them using the exact original schema (including the briefly used
uniform integer-timestamp v1 layout); only the next mutating CAS writes
v2. A never-claimed legacy job retains its provable initial `not_before`;
other legacy admission ages are unknown rather than fabricated from retry time.
Status reports unknown count and null overall oldest age when any pending age
is unknown. A pinned v1 in-flight fixture verifies identity, fence and lease
survive the format transition. No deployed migration receipt is claimed. Operator replay, retention and deployed
supervision/restore qualification remain open.

### Pure queue model dependency boundary

The first standalone native model build (source `af8633e8375`, admitted
attempt-4 compiler, two workers) timed out after 900 s; 24 of 266 native
modules had been built at the last reported staging tick. No assertion ran.
Log SHA-256: `5b852b3818307f23ae6c9f7f2dde4ab9b3cff6ddfd333b8b7756f7abd1d9a2d1`.
The model previously imported the full provider publication module just for
its immutable result record and deterministic topic identity. The new pure
`gateway_github_publish_contract_v2` owner preserves identical field order,
types and topic derivation; the old facade explicitly reexports both names.
No queue transition or provider write policy changes. The standalone probe
now imports the pure contract, tests a pre-expiry claim and independently
rejects the current owner's stale fence; it does not exercise durable CAS or
remote operations. The existing queue SSpec imports the old facade and
passes the result directly to enqueue, so native execution of that SSpec
also gates compatibility across the new boundary.

The reduced contract probe **built and executed** from source
`407807852604dc1467b059d101c2cc38fc81d8d9` using the admitted attempt-4
compiler SHA-256 `5113610940bf2fc94e281a7a19d63059b4997d86a552476ca5795861e82d4e20`.
Build exit 0, probe SHA-256
`cf6e46b31fd243f3c61534ffafc35b697dd335114054dd774a8c4355ba2ee0fe`,
run exit 0. Actual output: `PASS gateway_queue_model_native_probe: immutable
identity, wire recovery, fencing, exact observation, base conflict`.
Build log SHA-256 `5911b84739199d13df5e7bd0e679f83bd3a3963833a43babddbe58d1c5df29bb`;
run log SHA-256 `e4a2c743d4503f3bf2b107f25851f210ced9dfbf8dbfe5551921152e4edef23d`.
The executable includes the pre-expiry and stale-fence/current-owner tests.
This qualifies the standalone transition/codec scenario only, not the
provider facade, store CAS persistence, worker crashes or live delivery.
