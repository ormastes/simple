# Simple ERP Feature Requirements

- REQ-001: The example shall expose an easy mode and pro mode concept.
- REQ-002: The example shall include a CRM lane.
- REQ-003: The example shall include reservation infrastructure for meeting,
  hotel room, and restaurant-style resources.
- REQ-004: The example shall include selling infrastructure for online shop,
  unmanned shop, restaurant, coffee/meal/bakery, auction, and retail shop lanes.
- REQ-005: Easy mode shall show a daily action summary for open leads, open
  reservation slots, and unpaid selling work.
- REQ-006: Pro mode shall show numeric operational totals for CRM pipeline,
  reservation capacity, and unpaid sales.
- REQ-007: CRM shall support account/contact lead ownership, quote approval
  totals, and moving a lead to a new stage with a next action.
- REQ-008: Reservation shall reject over-capacity booking and support booking,
  holds with deposit, cancellation, and no-show state.
- REQ-009: Selling shall support paid/unpaid order state and totals across online
  shop, unmanned shop, restaurant coffee/meal/bakery, auction, and retail shop.
- REQ-010: Pro mode shall expose payment audit visibility for every sample
  selling channel.
- REQ-011: The example CLI shall support `easy` and `pro` mode arguments and a
  combined default output.
- REQ-012: The production core shall expose RBAC role checks for admin,
  operator, and auditor users.
- REQ-013: The production core shall validate CRM, reservation, and sale records
  before workflow use.
- REQ-014: The production core shall expose audit event evidence for controlled
  actions.
- REQ-015: The production core shall expose inventory availability and paid
  order fulfillment checks for store workflows.
- REQ-016: The production core shall expose tenant/session validation.
- REQ-017: The production core shall expose idempotent append-only ledger entry
  checks and account balance math.
- REQ-018: The production core shall expose backup/restore recovery readiness
  checks.
- REQ-019: The production core shall expose tamper-evident audit chain checks.
- REQ-020: The production core shall redact session secrets from operator
  output.
- REQ-021: The production core shall expose operational health and restore
  parity checks.
- REQ-022: The production core shall expose schema migration status, repository
  snapshots, and restore/snapshot parity.
- REQ-023: CRM, reservation, and sale write attempts shall pass tenant/session,
  RBAC, validation, audit, and ledger/idempotency gates before acceptance.
- REQ-024: Guarded writes shall emit explicit decisions and receipts for
  accepted and denied outcomes.
- REQ-025: The production core shall expose an aggregate readiness gate covering
  identity, RBAC, validation, ledger, recovery, security, and guarded writes.
- REQ-026: The production core shall expose durable-store readiness separately
  and block production readiness when no durable store is available.
- REQ-027: A shared guarded-write framework module shall provide session→RBAC→
  validation→idempotency gates, with a closed-reason set: accepted, invalid-session,
  forbidden, invalid-record, duplicate-key.
- REQ-028: CRM, reservation, and sale lanes shall be reimplemented as modules on
  the guarded-write framework, inheriting all framework gates.
- REQ-029: A market lane shall support listings, orders, payments, stock depletion,
  seller payouts, and commission math as framework-gated write operations.
- REQ-030: A restaurant lane shall support menu items, table orders, kitchen routing,
  forward-only order state machine (open→kitchen→served→closed), bill split with
  round-up and tip math as framework-gated operations.
- REQ-031: A web route table shall map HTTP method+path to lane actions with
  read/write RBAC distinction and not-found handling.
- REQ-032: A suite entrypoint shall print per-lane accepted and denied counts
  plus route and framework gate evidence.
- REQ-033: An sspec unit test suite shall cover all five lanes with all four
  denial reasons (invalid-session, forbidden, invalid-record, duplicate-key).
- REQ-034: An sspec system test shall run the suite entrypoint end-to-end
  exercising both accept and deny paths across all lanes.
- REQ-035: A posting bridge shall turn accepted writes into accounting events
  plus balanced journal entries on the event-sourced kernel ledger, with
  balances derivable by projection (no stored counters); the suite entrypoint
  shall demonstrate the flow.
- REQ-036: The guarded-write gate shall support threshold+role approval; writes
  at or above a lane threshold without the approver role shall be denied with
  closed reason needs-approval.
- REQ-037: A reporting module shall derive per-lane accepted/denied/revenue KPIs
  and totals from suite data.
- REQ-038: A dashboard generator shall render a self-contained HTML dashboard
  (inline CSS, no external assets, HTML-escaped values) with KPI tiles and
  per-lane status cards, verified by an sspec system test.
- REQ-039: The kernel shall persist the event log to a durable file with a
  content checksum, and load shall fail closed (empty log) on any header, count,
  or checksum mismatch.
- REQ-040: Ledger balances shall support materialized snapshots such that
  snapshot-plus-tail equals a full projection replay.
- REQ-041: Idempotency keys shall be checkable through a bucketed key index
  rather than full-list scans.
- REQ-042: Multi-tenant writes shall drain through a per-tenant FIFO commit
  queue that commits atomically and preserves cross-tenant ordering guarantees.
- REQ-043: Roles and ordered approval chains shall be registry data
  (RoleDef/ApprovalChain), so org policy changes require no framework edits.
- REQ-044: The ERP shall provide an accounting lane (`lanes/accounting.spl`),
  expanded 10-account Chart of Accounts posting bridges (`kernel/posting.spl`),
  fiscal period close guards, and derived financial statements (`report/financials.spl`:
  Trial Balance, Income Statement, Balance Sheet).
- REQ-045: The ERP shall provide an inventory lane (`lanes/inventory.spl`)
  with multi-warehouse stock moves, moving-average unit cost, reservation/issue
  guards preventing negative stock, valuation, and reorder alerts.
- REQ-046: The ERP shall provide a purchasing lane (`lanes/purchasing.spl`)
  with supplier records, purchase order lifecycle, partial/full goods receipt,
  and tolerance-checked 3-way match (`PO <-> Receipt <-> Vendor Bill`).
- REQ-047: The ERP shall provide an HR & payroll lane (`lanes/hr.spl`) with
  employee validation, PTO leave approval/deduction, billable timesheets, and
  gross-to-net payroll runs integrated with balanced GL posting.
- REQ-048: The ERP shall provide a manufacturing/MRP lane (`lanes/manufacturing.spl`)
  with multi-component BOMs, unit cost rollup, component demand math, forward-only
  work orders, and yield calculation in basis points.
- REQ-049: The ERP shall provide a project management lane (`lanes/project.spl`)
  with projects, forward-only tasks, logged hours, margin, and budget burn math.
- REQ-050: The ERP shall provide a customer support/helpdesk lane (`lanes/support.spl`)
  with forward-only ticket lifecycle (`open -> in_progress -> resolved -> closed`)
  and SLA breach detection.
- REQ-051: CRM and sales lanes shall support contacts, activities, probability-weighted
  pipeline forecasting, quote discount/tax calculation, quote-to-sale conversion,
  and credit note validation, unified with all 12 lanes via `erp_lanes()` and
  `src/erp_suite.spl`.
- REQ-052: The durable `enterprise_*` library shall include `enterprise_project`
  and `enterprise_support` modules adhering to the frozen 5-rung guarded-command
  sequence (`session -> rbac -> validation -> idempotency -> UoW effects`) and
  frozen `reason_set()`.
