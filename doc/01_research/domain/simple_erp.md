# Domain Research: Simple ERP

ERP products commonly group business work around CRM, sales, inventory,
accounting, ecommerce/POS, appointments/reservations, and reporting. ERPNext and
Odoo both expose broad module catalogs that combine CRM, selling, stock,
appointments/POS/ecommerce, and back-office controls.

For this example, the smallest useful domain slice is a feature catalog that
keeps small-business easy flows separate from professional audit/detail flows.

## Feature-Needs Matrix by Product Area

| Area | Must-Have | Nice-to-Have | Local Coverage | Gap |
|------|-----------|--------------|-----------------|-----|
| **ERP Core** | Accounts & ledger, multi-tenant RBAC, session mgmt, audit trail, validation gates | Budget tracking, cost allocation, multi-currency | REQ-017,025,026; src/lib/*/ledger, web_framework auth; catalog.spl audit chain + restore parity (REQ-018,019) | Approval workflows, durable backup/restore service |
| **CRM** | Leads, accounts/contacts, pipeline stages, quotes, activities/next-actions | Segment scoring, funnel analytics, bulk actions | REQ-002,007,023; examples/12_business/simple_erp lane | Territory mgmt, forecast, email sync |
| **Market** | Listings, orders, payments, seller payouts, stock depletion, commission math | Bulk listing tools, rating/review, recommendation | Partial; payment lib exists (src/lib/nogc_async_mut/payment) | Market lane module (REQ-029), order→stock sync, payout ledger |
| **Restaurant** | Menu items, table orders, kitchen routing, bills with split/tips, reservations, no-show tracking | Loyalty, delivery zone mgmt, prep time estimates, mobile order | Partial; examples/06_io/restaurant_webapp has menu/order/payment; REQ-003,008,009 | Forward-only state machine (REQ-030), bill split math, full kitchen workflow |

## Architecture Alignment

All five lanes run on a shared guarded-write framework (REQ-027) deployed in examples/12_business/simple_erp atop a durable store candidate (examples/11_advanced/simple_db). Each lane module (CRM, reservation, sale, market, restaurant) inherits session→RBAC→validation→idempotency gates, with a web route table (REQ-031) mapping HTTP method+path to lane actions and read/write RBAC. Acceptance/denial evidence flows through a suite entrypoint (REQ-032) with per-lane counters and sspec unit/system coverage (REQ-033,034).

## Open-Source ERP Baseline Comparison Matrix

Minimum baseline feature parity benchmarked against leading open-source ERPs (**Odoo Community**, **ERPNext**, **Dolibarr**, **Tryton**, **Apache OFBiz**, **iDempiere**):

| ERP Pillar | Open-Source Baseline (Odoo CE / ERPNext / Dolibarr / Tryton / OFBiz / iDempiere) | `examples/12_business/simple_erp` (12-Lane Suite) | `src/lib/nogc_sync_mut/enterprise_*` (Durable Store Suite) |
|---|---|---|---|
| **Accounting & Finance** | General Ledger, Chart of Accounts, AR/AP invoices, fiscal period lock, Trial Balance, P&L, Balance Sheet | `kernel/posting.spl` (10-account COA), `lanes/accounting.spl` (AR/AP invoices, period close), `report/financials.spl` (Trial Balance, Income Statement, Balance Sheet) | `enterprise_gl`, `enterprise_finance`, `enterprise_tax`, `enterprise_fx`, `enterprise_assets`, `enterprise_expense` |
| **Inventory & WMS** | Multi-warehouse stock, reservations, transfers, negative-stock guard, moving-avg valuation, reorder alerts | `lanes/inventory.spl` (`StockItem`, `StockMove`, moving-avg cost, reservation/issue guards, reorder alerts) | `enterprise_inventory`, `enterprise_warehouse`, `enterprise_transfer`, `enterprise_fulfillment` |
| **Purchasing / Procurement** | Suppliers, PO lifecycle, partial/full receipts, 3-way match (PO/Receipt/Bill) | `lanes/purchasing.spl` (`Supplier`, `PurchaseOrder`, `receive_po_goods`, `three_way_match`, `mark_po_billed`) | `enterprise_procurement` |
| **Sales & Order-to-Cash** | Quotes, discounts/tax, quote-to-order conversion, invoicing, credit notes/returns | `lanes/sale.spl` (`Sale`, `Quote`, `quote_net_total`, `convert_quote_to_sale`, `CreditNote`) | `enterprise_sale`, `enterprise_pricing`, `enterprise_returns`, `enterprise_subscription`, `enterprise_storefront`, `enterprise_payment` |
| **CRM** | Leads, contacts, activities, pipeline stages, probability-weighted forecast | `lanes/crm.spl` (`Lead`, `Contact`, `Activity`, `weighted_pipeline_value`, `active_open_lead_count`) | `enterprise_crm`, `enterprise_loyalty`, `enterprise_channel` |
| **HR & Payroll** | Employee directory, PTO/leave approval, timesheets, gross-to-net payroll posting to GL | `lanes/hr.spl` (`Employee`, `LeaveRequest`, `Timesheet`, `run_payroll`, `journal_for_payroll`) | `enterprise_hcm` |
| **Manufacturing / MRP** | Multi-component BOMs, unit cost rollup, component demand, work orders, scrap/yield | `lanes/manufacturing.spl` (`Bom`, `BomLine`, `WorkOrder`, `bom_unit_cost_minor`, `yield_bps`) | `enterprise_manufacturing`, `enterprise_quality` |
| **Projects & Timesheets** | Projects, task state machine, logged hours, budget burn, project margin | `lanes/project.spl` (`Project`, `ProjectTask`, `project_margin_minor`, `project_burn_bps`) | `enterprise_project` |
| **Support / Helpdesk** | Tickets, assignment, forward-only workflow, SLA breach tracking | `lanes/support.spl` (`Ticket`, `sla_breached`, `open_ticket_count`, `breached_ticket_count`) | `enterprise_support`, `enterprise_notifications` |
| **Verticals & Governance** | POS/Booking/Marketplace, RBAC, audit trail, idempotency, multi-tenancy | `lanes/{reservation,market,restaurant,clinic}.spl`, `framework/guarded.spl`, `erp_suite.spl`, `kernel/durable_log.spl` | `enterprise_booking`, `enterprise_restaurant`, `enterprise_session`, `enterprise_outbox`, `enterprise_store` |
