<!-- Provenance: donor_repo=https://github.com/ormastes/simple-erp donor_sha=420d1b3d5ef6202b8e0807bd4c6d019d78a19176 donor_path=doc/business_framework_guide.md -->

# Guide: Business Suite Framework (in-repo)

How to run, extend, and verify this suite. Paths are relative to the repo root
of the parent checkout (`examples/12_business/simple_erp/...`); inside this
submodule they map to `src/...` and `ubs_test/...`.

## Run everything

```bash
bin/simple test examples/12_business/simple_erp/ubs_test/ --mode=interpreter   # 21 unit specs
bin/simple examples/12_business/simple_erp/src/business_suite.spl              # per-lane gate evidence
bin/simple examples/12_business/simple_erp/src/dashboard_main.spl              # HTML dashboard
bin/simple examples/12_business/simple_erp/src/extension_demo.spl              # 6th business, zero framework edits
bin/simple examples/12_business/simple_erp/src/bigbiz_demo.spl                 # durability/snapshot/queue/org evidence
```

SPipe/SSpec verification caveat: grep spec output for `✗` / `N failures`, not
just `PASS` — the interpreter runner's file summary can report green despite
failing examples (tracked in the parent repo:
`doc/08_tracking/bug/test_runner_interpreter_file_summary_greenwash_2026-07-03.md`).

## Add a new business (3 steps, zero framework edits)

1. Lane module `src/lanes/<name>.spl`: domain structs + `validate_*` verdict +
   `submit_*_write` calling `gate_write_for(lanes, ..., "<name>.write", ...)`.
2. Register: `lanes.push(lane_def("<name>", "/api/<name>/...", threshold_minor, approver_role))`.
3. Done — RBAC (`role_can_for`), routes (`routes_for`/`dispatch_for`), gating,
   and dashboard cards derive from the registry (`src/framework/registry.spl`).

Working proof: `src/extension_demo.spl` (clinic lane).

## Policy is data

Roles (`src/framework/org.spl` RoleDef: all_actions / writes_lanes /
extra_actions) are the gate's single RBAC source — `role_can_for` delegates to
`org_role_can(default_roles(), ...)`. Approval: `gate_write_with_approval`
(`needs-approval` at/over threshold) + ordered `ApprovalChain`.

## Gate contract

session → RBAC → validation → idempotency; closed reasons
`accepted | invalid-session | forbidden | invalid-record | duplicate-key | needs-approval`.

## Kernel guarantees

Event log is the only write point; balances are projections (Σ signed lines
== 0). Persistence: `src/kernel/durable_log.spl` (escaped fields, injective
checksum, fail-closed load). Volume: `snapshot.spl` (snapshot+tail == full
replay), `key_index.spl` (bucketed idempotency). Concurrency:
`commit_queue.spl` (per-tenant FIFO, atomic drain).
