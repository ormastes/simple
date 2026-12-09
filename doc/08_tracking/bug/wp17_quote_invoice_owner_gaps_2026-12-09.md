# WP-17 quote -> invoice: steps with no owner (2026-12-09)

Status: OPEN (order tax, multi-line invoice and invoice numbering closed 2026-12-09; quote/partial-payment open). Lane: WP-17 business slice ("End-to-end CRM -> quote ->
invoice/order through qualified DB").

## What exists (probed green)

`test/01_unit/lib/nogc_sync_mut/enterprise_quote_to_invoice_spec.spl`:

- CRM lead -> qualified -> opportunity -> won (`enterprise_crm/crm.spl`); a won
  opportunity refuses further stage moves (`opp_transition_allowed`, crm.spl:89).
- Discount and tax rounding: ROUND-HALF-UP on the minor unit
  (`pricing_percent_discount`, pricing.spl:123; `tax_round_half_up`, tax.spl:98),
  tax rounded PER LINE (`tax_breakdown`, tax.spl:139). Pinned with a fixture where
  half-even and per-invoice rounding give different totals (584 vs 583).
- Invoice as a balanced `gl_post` entry (AR 7652 = revenue 7068 + tax 584),
  seen once by `gl_trial_balance_of` and `fin_trial_balance`; a partial payment
  leaves AR exactly 4652.

## Fixed in this change

1. `fin_ar_open` (`enterprise_finance/finance.spl:120`) reported the order's
   original revenue credit as open AR, so an order partly settled through the
   journal still showed its full amount (and a tax-inclusive receivable would
   be understated). It now reports the order's `accounts_receivable`
   debit - credit. Repro: `it "lists a partly settled order at its remaining
   receivable"` (5997 - 2000 = 3997; was 5997).
2. `sale_place_order` (`enterprise_sale/goods_sale.spl:149`) accepted a second
   order under an existing order id with a new idempotency key: double AR,
   double stock reservation. It now denies `invalid-record` (replays still
   return the recorded result). Repro: `it "refuses a second order under an
   already used order number"`. Generalization: the replay path of the same
   spec family (`goods_sale_vertical_spec.spl`) still passes.

3. A placed goods order posted no tax (was `goods_sale.spl:174`, AR/sales_revenue
   only). `sale_place_order_taxed` (`enterprise_sale/goods_sale.spl`) now computes
   the tax through the tax owner (`tax_effective_rate_bp` + `tax_round_half_up`,
   category `goods`, round-half-up per line on minor units) and posts
   Dr AR net / Cr sales_revenue net and Dr AR tax / Cr tax_payable tax via
   `gl_post_pair` in the order's UoW. `sale_refund_order` reverses the tax too
   (Dr tax_payable / Cr cash). `sale_place_order` keeps its signature and is the
   untaxed (no jurisdiction) form. Repro: `enterprise_order_tax_spec.spl`
   `it "a placed order posts its tax ..."` (AR 6492, tax_payable -495; was 5997 / 0);
   generalization: `it "a refund after payment gives the tax back ..."` (every
   account 0, journal balanced). The spec's `@tag:in-development` is removed and
   the file renamed `enterprise_order_tax_spec.spl` (4/4 pass). Review fix: a
   named jurisdiction with no configured rate (mistyped/unknown) is denied
   `invalid-record` before any effect instead of booking the order untaxed
   (`it "an order in an unknown jurisdiction is refused ..."`); the jurisdiction
   is stored on the order's `created` event (`sale_order_jurisdiction`) and a
   same-key replay posts nothing (`it "a replayed taxed order ..."`).

4. Multi-line invoice + gap-free numbering (closed 2026-12-09). New owner
   `enterprise_sale/sales_invoice.spl`: `sale_issue_invoice(..., jurisdiction,
   lines: [SaleInvoiceLine])` taxes each line through `tax_effective_rate_bp` +
   `tax_round_half_up` (per line, as `sale_place_order_taxed` and
   `tax_breakdown` do), totals = sum of lines, posts Dr AR / Cr sales_revenue
   net and Dr AR / Cr tax_payable tax via `gl_post_pair` under ref `INV-<n>`.
   The number is `last + 1` of the tenant, read inside the UoW; the header row
   (the number) is written last; every refusal (empty lines, qty/price <= 0,
   unknown sku `not-found`, no rate `invalid-record`, period lock) happens
   before the UoW, so it burns no number; a same-key replay returns the
   recorded number. Authorization: `session_valid` + `role_allows(...,
   "sale.order.place")` (no new action; a `sale.invoice.issue` grant would need
   the foundation ADR). Specs: `enterprise_sales_invoice_spec.spl` 5/5 —
   repro `it "a three-line invoice with mixed tax rates ..."` (tax 679, AR
   10796; per-invoice grouping would give 678) and `it "invoice numbers run 1,
   2, 3 per tenant independently"`; generalization: refused-invoice-no-gap,
   replay, authz. Red before: module absent (`does not export
   'sales_invoice'`). Sabotage: dropping the tenant filter in
   `sale_invoice_last_number` turns the numbering example red (4/5), restored.
   Known limit: single-writer store; concurrent writers on one tenant would
   need a unique (tenant_id, invoice_no) constraint the non-ACID backends lack.

5. Review fixes to `sale_issue_invoice` (PR #15798, 2026-12-09):
   - i64 overflow was accepted (qty 2^62 x 4 + 1 x 5 stored net 5). qty x unit,
     net x rate_bp + 5000 and the running totals are now checked against
     2^60 - 1 before the UoW and refused `invalid-record`. Spec `it "an invoice
     whose amounts overflow is refused instead of wrapping"`.
   - Line, header, outbox, audit, idempotency and commit writes after the GL
     post were unchecked. Each is now checked: on failure the UoW is rolled
     back and the call returns `store-error`. Test seam:
     `sale_issue_invoice_faulted` / `SaleInvoiceFaults`. Spec `it "a write that
     fails after the journal posting rolls the invoice back and burns no
     number"`.
   - (tenant, invoice_no) uniqueness. The store enforces no UNIQUE (probed: a
     duplicate insert under UNIQUE(a, b) returns true). The number is now
     1 + max(header numbers, `INV-<n>` journal refs), so an entry left by a
     non-ACID rollback is never reused. The header insert is also preceded by
     an in-UoW existence check (`conflict`). Spec `it "a journal entry already
     holding INV-n is never reused by a new header"`.
   - The same idempotency key with a different request (lines or jurisdiction)
     is now refused `conflict`; the request is stored on the header. Spec
     `it "the same idempotency key over different lines is a conflict ..."`.
   - A GL post failure inside the UoW now returns `invalid-transition` only
     when the period is closed, otherwise `store-error`.
   - Sabotage: each of the four fixes was disabled in turn, and its spec went
     red (8/9 or 7/9). All were restored.

## Still open (no owner)

| Gap | Where it would live | Probe | Unblock condition |
|-----|--------------------|-------|-------------------|
| no quote entity | none (grep `quote` in `src/lib/nogc_sync_mut/enterprise_*`: 0 owners) | not probeable: no API | a sales-document owner with quote lines + accept + edit-after-accept refusal |
| invoice lines carry no discount / not linked to a quote or order | `sales_invoice.spl` `SaleInvoiceLine` (no discount field, no source quote/order id); no stock reservation | not probeable: no quote | quote owner; invoice built from an accepted quote with `pricing_percent_discount` per line, totals equal to the quote |
| invoice unit price not checked against the catalog | `sale_issue_invoice` (`sales_invoice.spl`) uses `sale_product_price` only as an existence check; any `unit_cents > 0` is accepted | not probed (record only, review P2) | a pricing policy (catalog price, or catalog price minus an authorized discount) checked before the UoW |
| no dedicated invoice role action | `sale_issue_invoice` gates on `role_allows(role, "sale.order.place")`; every role that may place orders can issue invoices, so a role that may place orders but must not invoice (e.g. a cashier) cannot be expressed (`foundation.spl:92 role_allows`) | not probed (record only, review P2) | a `sale.invoice.issue` action in the foundation role table (needs the foundation ADR) |
| no partial-payment command | `sale_pay_order` (goods_sale.spl:198) is all-or-nothing; the probe settles through `gl_post_pair` | green spec uses the GL seam | a guarded payment-allocation command |
| channel orders are imported untaxed | `enterprise_channel/channel_hub.spl:345` calls `sale_place_order` (no jurisdiction) | not probed: channel orders carry no ship-to jurisdiction | channel import maps the external order's ship-to to a jurisdiction and calls `sale_place_order_taxed` |

Proposed ADR-008 / `config/api/capability_owners.sdn` row (not edited here):
`sales_document` (quote/order/invoice lines, numbering) -> a single owner under
`src/lib/nogc_sync_mut/enterprise_sale/`, posting only via `enterprise_gl`.
