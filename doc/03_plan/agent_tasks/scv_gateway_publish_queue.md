# Local SCV queue lane

Owner: current Codex session. Sidecar implementation: N/A (one small shared
state machine and store owner). Review: normal/highest model after actual
installed-runner execution. Shared interfaces:
ScvGatewayPublishQueueV1, ScvGatewayPublishQueueJobV1,
scv_gateway_queue_enqueue_v1, scv_gateway_queue_claim_v1,
scv_gateway_queue_finish_v1, scv_gateway_queue_store_enqueue_v1, scv_gateway_queue_store_claim_v1.
No live mutation or fake acceptance in local fixtures.
