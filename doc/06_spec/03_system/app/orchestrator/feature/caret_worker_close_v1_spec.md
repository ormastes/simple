# Check which remote attempt may be closed

**Status** `AUTHORED` · REQ-CSO-09 · [Executable spec](../../../../../../test/03_system/app/orchestrator/feature/caret_worker_close_v1_spec.spl) · [Operator guide](../../../../../07_guide/app/llm/cs_distributed_workers.md)

**Source SHA-256** `fb6e9684a927c1737cf1d008a93b1711330fbb04505e97893abe5e143b787d51`

## Check controller admission

1. Start with a running allocation, a matching 64-byte nonce and a matching positive generation. Expect no refusal.
2. Remove or replace the nonce, change the generation, or set the received generation to zero. Expect an ownership or stale-generation refusal.
3. Try a non-running allocation, a retained worktree and unavailable workers. Check the refusal reason before dispatch.

## Check ownership on the worker

1. Vary the receipt, worker instance, attempt path and stderr path separately. Each substitution must fail ownership validation.
2. Keep the original binding and mark the pane live, the attempt crashed or the worktree retained. Expect refusal.
3. Provide an exact match for a clean exit with status zero, no live pane and no worktree. Expect admission.

## Run the spec

```sh
SIMPLE_LIB=src bin/simple test test/03_system/app/orchestrator/feature/caret_worker_close_v1_spec.spl --mode=interpreter
```

Execution is unverified. These checks do not launch or remove live remote containers.
