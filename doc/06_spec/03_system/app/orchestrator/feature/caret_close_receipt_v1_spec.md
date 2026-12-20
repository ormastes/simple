# Caret close receipts

**Status** `AUTHORED` · [Executable spec](../../../../../../test/03_system/app/orchestrator/feature/caret_close_receipt_v1_spec.spl) · [Operator guide](../../../../../07_guide/app/llm/cs_distributed_workers.md)

**Source SHA-256** `9d975d0f1b1ea5c171511b28c8a07706cc363952990d8e4ffc1c3aa3aeef0daf`

## Interpret a close result · CARET-02

1. Compare an unknown target with a successful pane-only close. Expect `close-failed` and `closed` respectively. Neither should claim worktree or temporary file removal.
2. Leave an attempt directory or a stderr file behind. Even a cleanup message must yield `close-failed` with temporary removal false. Simulate an engine removal error with no paths remaining and expect failure again. Only an exact success result with absent temporary paths should mark them removed.
3. Keep the worktree and remove the session record. Expect failure. Restore `session.sdn` and expect `crashed-preserved` with both deletion flags false. This result describes retained evidence. Podman still requires a fresh launch.

These examples exercise receipt interpretation with temporary filesystem fixtures. They do not start an engine.

## Run the spec

From the checkout root, use a self-hosted Simple runtime.

```sh
SIMPLE_LIB=src bin/simple test test/03_system/app/orchestrator/feature/caret_close_receipt_v1_spec.spl --mode=interpreter
```

Record the executed count and any blocked examples separately. This manual describes expected outcomes.
