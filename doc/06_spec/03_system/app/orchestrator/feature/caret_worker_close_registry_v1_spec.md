# Check worker reservations after remote close

**Status** `AUTHORED` · REQ-CSO-09 · [Executable spec](../../../../../../test/03_system/app/orchestrator/feature/caret_worker_close_registry_v1_spec.spl) · [Operator guide](../../../../../07_guide/app/llm/cs_distributed_workers.md)

**Source SHA-256** `f77c3d575499c3c726c974634da3bba7ba762785e63329b7d2fddbef003592e0`

## Confirm one close while another agent runs

1. Reserve both worker slots and round-trip the two reviewer receipts through SDN. Present the sibling nonce for the first request. Expect refusal. Use the correct nonce and confirm the allocation ID.
2. Confirm the first close. Check that only its reservation disappears, its state is `Closed` and the second job stays `Running` with one active slot.
3. Apply a delayed launch receipt to the closed request. It must be refused.

## Lose the close acknowledgement

1. Attempt closure with a legacy receipt and then a stale lease. Expect refusal before dispatch.
2. Record an unconfirmed close and reconcile a worker restart. The job must remain `CloseUncertain` with its reservation held.
3. Check that relaunch and a repeated close both fail.

## Run the spec

```sh
SIMPLE_LIB=src bin/simple test test/03_system/app/orchestrator/feature/caret_worker_close_registry_v1_spec.spl --mode=interpreter
```

Execution is unverified. These checks do not launch or remove live remote containers.
