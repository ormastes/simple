# Validate remote close acknowledgements

**Status** `AUTHORED` · REQ-CSO-09 · [Executable spec](../../../../../../test/03_system/app/orchestrator/feature/caret_worker_close_reply_v1_spec.spl) · [Operator guide](../../../../../07_guide/app/llm/cs_distributed_workers.md)

**Source SHA-256** `c05f0a48a854e0a5e1f28f8a5583d0aec7bbffcb36da76adebb149a64482b9eb`

## Confirm a completed close

1. Create a version 1 worker reply with the matching request UID and receipt digest. Set status to `closed` and `ok` to the boolean true.
2. Omit the code or set it to integer zero. Both replies must be uncertain. Use an explicit empty string to confirm the close.
3. Substitute another UID or digest, set `ok` to false or use a string in its place. Every variation must be uncertain.

## Keep a running attempt eligible for another close

1. Set status to `close-failed` and code to `worker-close-not-finished`.
2. Omit `ok`, use the string `"false"`, or set it to true. Expect an uncertain outcome in each case.
3. Supply boolean false and verify the controller recognizes the unfinished attempt. Change the version to a string and verify the outcome returns to uncertain.

An uncertain reply must preserve the reservation and prevent automatic retries. The [registry spec](caret_worker_close_registry_v1_spec.md) covers that state transition.
