# TUI Design Mockups — Simple Developer Server Operator Console

**Accessibility & ANSI Color Tokens:** `BLUE` (`\x1b[34m`) headers, `GREEN` (`\x1b[32m`) ready/pass, `YELLOW` (`\x1b[33m`) draining/reconciling, `RED` (`\x1b[31m`) denied/failed/egress-alert, `RESET` (`\x1b[0m`). Full keyboard navigation (`j/k`, `Enter`, `r` refresh, `d` drain, `q` quit).

```text
+------------------------------------------------------------------------------+
| SIMPLE DEV SERVER :: single_team :: 127.0.0.1:8780 :: READY [healthy]       |
+------------------------------------------------------------------------------+
| Health: alive=true  migrations=true  lease=true  deps=true  traffic=true     |
|------------------------------------------------------------------------------|
| Service Component         Kind        Gen   InFlight  OwnerEpoch  State      |
| tracker.issue_edit        stateless    v4     2/32    gen=4       READY      |
| files.multipart_upload    partition    v2     1/16    gen=7       ACTIVE     |
| scv.publish_worker        msg_driven   v3     1/64    fence=12    RECONCILE  |
| ops.checkpoint_sched      singleton    v2     0/1     lease=9     HELD       |
|------------------------------------------------------------------------------|
| SCV Queue: 1/64 queued | Uncertain: 0 | Egress: ACTIVE | Restore: VERIFIED   |
| Keys: [Enter] Inspect  [d] Drain Gen  [c] Checkpoint  [p] Pause Egress [q]  |
+------------------------------------------------------------------------------+
```
