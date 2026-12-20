# Operator & Developer Guide — Simple Developer Server (`simple_dev_server`)

**Entry Point:** `src/app/dev_server/main.spl`
**Policy Catalog:** `config/dev_server/developer_server_policy_v1.sdn`

## Quick Commands

```bash
# Validate deployment policy SDN
simple_dev_server policy-check --path config/dev_server/developer_server_policy_v1.sdn

# Run deployment-aware readiness diagnostics (distinguishes alive/migrations/lease/deps/ready)
simple_dev_server doctor --profile local_dev
simple_dev_server doctor --profile single_team

# Inspect canonical capability discovery (SDN default, --json explicit interop)
simple_dev_server capabilities --sdn
simple_dev_server capabilities --json

# Inspect an SWA archive (enforces META-SWA/descriptor.sdn & rejects conflicting duplicates)
simple_dev_server swa-inspect path/to/app.swa

# Inspect a non-web .spk package (service_manifest.sdn / cli_manifest.sdn / composition.sdn)
simple_dev_server spk-inspect path/to/service.spk

# Managed service lifecycle
simple_dev_server service list
simple_dev_server service deploy tracker-edit 1.0.0
simple_dev_server service inspect tracker-edit
simple_dev_server service rollback tracker-edit

# Start loopback HTTP host (routes: /health, /v1/capabilities, /v1/{projects,rooms,meetings}/..., /app/<mount>/..., /v1/invoke)
simple_dev_server --serve 127.0.0.1:8780 --max-requests 50

# Bidirectional remote client CLI over HTTP
simple_dev_server client capabilities --addr=127.0.0.1:8780
simple_dev_server client issue-create --addr=127.0.0.1:8780 --principal=alice --project=simple --body="Defect title"
simple_dev_server client issue-view --addr=127.0.0.1:8780 --principal=alice --project=simple --arg=ISSUE-1
```

## Operational Safety Notes

- **Identity Keys:** `single_team`, `team_ha`, and `large_collab_1m2` profiles refuse startup if `ssod` deterministic fixture seeds are detected (`SSOD_FIXTURE_SEED_FORBIDDEN_IN_HOSTED_MODE`).
- **Restore Drills:** Always keep external egress paused (`egress_paused=true`) while restoring the 13-owner checkpoint archive, invalidate stale sessions/tickets, rebuild derived search/trace indexes, and reconcile uncertain SCV/Mail outbox entries before unpausing external workers.
- **Scale Qualification:** Large collaboration claims require independent distributed receipts passing `1,200,000` distinct authenticated users and `1,000`-participant single-room decoded-media measurements; synthetic or socket-only runs fail closed with `QUALIFICATION_EVIDENCE_INCOMPLETE`.
