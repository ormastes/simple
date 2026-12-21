# Simple ERP example

# Simple ERP example

> [!NOTE]
> **This directory moved to [ormastes/simple-erp](https://github.com/ormastes/simple-erp).** It is a frozen Phase 1 transition snapshot kept so `ormastes/simple` keeps building; make changes in the destination repository.

| | |
|---|---|
| Repository | [simple-erp/src](https://github.com/ormastes/simple-erp/tree/main/src) |
| Build & install | [destination README](https://github.com/ormastes/simple-erp/blob/main/README.md) (build and installation) |
| Issues & tracking | [destination SDN trackers](https://github.com/ormastes/simple-erp/blob/main/doc/08_tracking/README.md) |
| Snapshot | [`e4b3a8fa0fb`](https://github.com/ormastes/simple/tree/e4b3a8fa0fbc2dae61c081ce1db44860a0d17571/examples/12_business/simple_erp) (e4b3a8fa0fbc2dae61c081ce1db44860a0d17571), taken from `release/1.0.0` |
| Destination baseline | [`6f3c1915cf5`](https://github.com/ormastes/simple-erp/commit/6f3c1915cf5697823d01245a35ac19ddc8c4ff21) (6f3c1915cf5697823d01245a35ac19ddc8c4ff21), PR #1 |
| Handoff & cutover gates | [repo_split_phase1_remaining_handoff_2026-12-16.sdn](../../../doc/03_plan/infra/ecosystem_presentation/repo_split_phase1_remaining_handoff_2026-12-16.sdn) |

Example planning module for a Simple ERP with two operator modes:

- Easy mode: guided CRM, reservation, and selling workflows for small teams.
- Pro mode: detailed operations, approval, accounting, inventory, and audit views.

Current scope is an in-memory Simple implementation: feature catalog, CRM lead
stage movement, reservation booking/cancel/no-show, selling payment totals, and
easy/pro dashboard summaries.
It now also includes production-core control examples for RBAC, validation,
audit events, inventory availability, and paid-stock fulfillment.
The latest slice adds tenant/session checks, idempotent ledger entry rules,
account balance math, and recovery checks.
Security/ops evidence now includes a tamper-evident audit chain, secret
redaction, health checks, and restore parity.
Persistence boundary evidence includes schema versioning, migration status,
repository snapshots, and restore/snapshot parity.
Guarded write evidence now proves CRM, reservation, and sale write attempts
pass through session, RBAC, validation, audit, and ledger/idempotency gates.
Write requests also produce decisions and receipts so accepted/denied outcomes
are explicit.
Readiness evidence aggregates identity, RBAC, validation, ledger, recovery,
security, and guarded-write gates for release handoff.
Durable-store readiness is intentionally blocked until the example has a
supported durable storage facade.

Run:

```bash
bin/simple test test/03_system/app/simple_erp/feature/ --mode=interpreter      # all 6 system specs
bin/simple examples/12_business/simple_erp/src/catalog.spl easy
bin/simple examples/12_business/simple_erp/src/catalog.spl pro
bin/simple test examples/12_business/simple_erp/ubs_test/ --mode=interpreter   # kernel + 12-lane + report specs
bin/simple examples/12_business/simple_erp/src/business_suite.spl              # 5-lane stock suite evidence
bin/simple examples/12_business/simple_erp/src/erp_suite.spl                   # 12-lane open-source ERP baseline suite
bin/simple examples/12_business/simple_erp/src/dashboard_main.spl              # HTML dashboard to stdout
bin/simple examples/12_business/simple_erp/src/extension_demo.spl              # 6th business, zero framework edits
bin/simple examples/12_business/simple_erp/src/bigbiz_demo.spl                 # durability/snapshot/queue/org evidence
```

## Open-Source ERP Baseline Coverage (`erp_suite.spl`)

Registered via `erp_lanes()` (12 lanes, zero framework edits):
- **Core ERP Lanes:** `accounting` (AR/AP invoices, fiscal period close, Trial Balance / Income Statement / Balance Sheet), `inventory` (multi-warehouse moves, moving-average cost, negative-stock guard), `purchasing` (PO lifecycle, partial receipts, 3-way match), `hr` (employees, PTO leave, timesheets, gross-to-net payroll), `manufacturing` (BOMs, work orders, yield), `project` (tasks, hours, margin, budget burn), `support` (tickets, SLA breach tracking).
- **Commercial & Vertical Lanes:** `crm` (leads, contacts, activities, weighted pipeline), `sale` (orders, quotes, credit notes), `reservation`, `market`, `restaurant`, plus `clinic` extension proof.

## Documentation

- [Business Suite Framework Guide](doc/business_framework_guide.md) — running specs/demos, adding lanes, RBAC policy, gate contract, and kernel guarantees.
