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
