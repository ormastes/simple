# Remote pane identity and read-only refresh

**Status** `AUTHORED` · [Executable spec](../../../../../test/01_unit/app/llm_caret/remote_pane_view_v1_spec.spl) · [Operator guide](../../../../07_guide/app/llm/cs_distributed_workers.md)

**Source SHA-256** `dcb8751e15e7e71b1ebd824d80ee3a798f9390345e6cc9b817c1c15766c9d083`

## Check writer identity

1. Match the attached session, client and generation. Change each independently and expect rejection. Request control before attaching and expect `remote-pane-not-attached`.

2. Simulate link loss after a snapshot. Even a valid grant must return `remote-client-snapshot-sync-required`. Apply a fresh snapshot, then verify a grant with integer epoch 2 succeeds. A text epoch of `"2"` or an integer zero must return `remote-client-invalid-lease`.

## Check a signed read-only view

1. Check the gateway target request and selected transport before accepting an attachment.
2. Display the remote read-only surface separately from the local dashboard.
3. Preserve the target, epoch, signed binding and transport throughout the view.
4. Set the next read deadline to 2000 ms. A ready view must wait at 1999 ms and become eligible at 2000 ms. A disabled deadline, a pending or lost read and end of file all suppress automatic reads. A deliberate retry of a lost read uses identical request bytes and appends output once.
5. Freeze after an authenticated replay gap or revocation. Confirm automatic reads stay disabled.
6. Bound retained output by discarding complete accepted receipts. Never cut a receipt in half.

## Run the spec

```sh
SIMPLE_LIB=src bin/simple test test/01_unit/app/llm_caret/remote_pane_view_v1_spec.spl --mode=interpreter
```

Execution remains unverified. These fixtures do not establish a live cross-host session.
