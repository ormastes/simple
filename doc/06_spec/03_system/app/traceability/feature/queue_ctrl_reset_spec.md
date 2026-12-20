# Queue controller reset

The [pilot declaration](../../../../../08_tracking/trace/features/queue_ctrl_pilot.sdn) links these two cases to the [executable spec](../../../../../../test/03_system/app/traceability/feature/queue_ctrl_reset_spec.spl) and the [controller](../../../../../../src/app/queue_ctrl_pilot/controller_v1.spl).

## S1 reset idle

**REQ-QUEUE-0042 · AC-QUEUE-01**. Enqueue one command and observe a busy controller. Call `queue_ctrl_reset_v1` and verify that the state returns to Idle, the pending count reaches zero and the idle invariant holds.

## S2-reset-pending

## S2 reset pending

**REQ-QUEUE-0043 · AC-QUEUE-02**. Enqueue three commands and complete one. Dispatch Reset through `queue_ctrl_apply_cmd_v1`. Verify that all three commands have completed, none remain pending and none were rejected. A second reset must leave the completion count at three.

## Collect and check the two cases

Run from a clean candidate checkout. Set `SIMPLE_CLI` to the actual executable from an independently admitted toolchain that supports interpreter execution and SSpec worker events. The caller owns toolchain admission. The gate compares the emitting worker with the supplied binary, and cannot determine whether the binary is approved for a release.

```sh
sh scripts/check/trace-enforce-gate.shs --range HEAD^..HEAD --run-queue "$SIMPLE_CLI"
```

The optional check also accepts `--github-event` or `--ref`. It checks HEAD and checkout cleanliness before and after execution. It creates a fresh directory, binds a unique attempt to the candidate commit and requires both cases to pass on one interpreter worker. The tally must match two passes with at least ten expectations. Missing, stale or inconsistent inputs exit 2.

Retain the directory identified by `evidence_ref` for diagnostics. Use `--queue-result <directory>/result` in place of `--run-queue` to inspect a saved stream without execution credit. The managed verdict covers local S1 and S2 behavior only. It grants no release qualification or TestDB admission. Formal writer coverage remains in [J09](traceability_enforcement_spec.md).
