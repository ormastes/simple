# SCV durable publish queue v1

Extends [topic writer v1](scv_gateway_github_topic_v1.md), not a second
publication authority. Completion plan A10 selects separate frozen outbox,
durable queue, guarded remote transport and landing/import boundaries.

The gateway publish owner validates the exact envelope and original
repository/principal grant before exposing a local prepared identity.
`gateway_publish_queue_v1` owns bounded scheduling state and deterministic
fenced transitions. `gateway_publish_queue_store_v1` persists canonical SDN
through `db/local_store` on a dedicated channel; it never invokes a provider
while holding the local SJ writer. A future worker consumes a committed lease
and uses the existing topic owner. Its result is separate from acceptance;
the queue cannot publish, merge or import by itself.

The queue state is parent-authoritative. A worker receives an immutable job
and lease generation, not a shared mutable queue. Only the durable store CAS
can advance a generation; stale snapshots and expired leases reject. The
source envelope is not copied into the queue. One ref has one logical job.
A worker interruption or uncertain result requires reconciliation, not
another mutation. A definitive absence observation permits a later guarded
attempt under the original identity, after grant/base revalidation.

Local API is not exposed through HTTP in this slice. Host binding, worker
dispatch, restart reconstruction, provider readback/retry, operator replay,
retention, live deployment and performance qualification remain separate
required work. Existing local store generation history retains committed
attempt snapshots; no new writer or independent outbox format is introduced.
