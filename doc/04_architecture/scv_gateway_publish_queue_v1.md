# SCV durable publish queue v1

Extends [topic writer v1](scv_gateway_github_topic_v1.md), not a second
publication authority. Completion plan A10 selects separate frozen outbox,
durable queue, guarded remote transport and landing/import boundaries.

The gateway publish owner validates the exact envelope, original request-bound
gateway-purpose preparation marker, durable intent and repository/principal grant before exposing a local prepared
identity. Scoped blob presence or a generic draft intent alone cannot create a preparation.
Receipt repair requires the existing intent and gateway-purpose marker. Legacy
direct-publisher receipts remain compatible; migration into the queue requires
a fresh authorized base observation and candidate verification.
`gateway_publish_queue_v1` owns bounded scheduling state and deterministic
fenced transitions. `gateway_publish_queue_store_v1` persists canonical SDN
through `db/local_store` on a dedicated channel; it never invokes a provider
while holding the local SJ writer. The worker tick consumes a committed lease, resolves the current trusted host
binding, reconstructs the exact canonical request from its outbox marker and
uses the existing topic owner. The same owner exposes its actual readback
observation to the worker, without a second provider read after a known result. Its result is separate from acceptance;
the queue cannot publish, merge or import by itself.

The queue state is parent-authoritative. A worker receives an immutable job
and lease generation, not a shared mutable queue. Only the durable store strict current-head CAS under the SJ lease
can advance a generation; stale snapshots and expired leases reject. The
source envelope is not copied into the queue. One ref has one logical job.
A worker interruption or uncertain result requires reconciliation, not
another mutation. A definitive absence observation permits a later guarded
attempt under the original identity, after grant/base revalidation.

The one-tick worker, exact restart reconstruction, authenticated HTTP
enqueue and host-only tick/status commands are implemented but unexecuted.
No HTTP handler invokes the worker. Separately supervised live deployment,
operator replay, retention and performance qualification remain required. Recovery after the local writer itself dies mid-commit still requires the
existing SJ owner recovery; the current restart test covers interruption after
a committed lease. Existing local store generation history retains committed
attempt snapshots; no new writer or independent outbox format is introduced.


Network admission combines the existing SJ writer prohibition with the
current durable queue lease and clock. Each authoritative readback is stored
as an immutable attempt-specific observation before the strict queue CAS;
base conflict is distinct from a topic-ref conflict. If completion races or
expires, the observation may remain evidence but the queue state is not
advanced by a stale worker. Expired work only calls the read port.
