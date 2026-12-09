# WP-17 quote -> invoice: steps with no owner (2026-12-09)

Status: OPEN (order tax closed 2026-12-09; single-line quote closed 2026-12-10; multi-line/numbering/partial-payment open). Lane: WP-17 business slice ("End-to-end CRM -> quote ->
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

4. No quote entity (2026-12-10). New owner `enterprise_sale/quote.spl`:
   revisioned quote records (lines: sku, qty, catalog unit price in minor
   units, jurisdiction, rate frozen at entry); states draft -> sent ->
   accepted | rejected, `expired` derived from a caller-passed epoch (no wall
   clock); lines only on a draft, `quote_revise` opens revision n+1 and marks
   n `superseded` (rows never rewritten); `quote_accept` books through the
   existing `sale_place_order_taxed` under order id `<quote>-R<rev>` and the
   deterministic order key `quote-accept:<quote>:r<rev>`, so a second accept
   (any key) or a retry after a crash between order and accept event returns
   the same order; price/rate drift since entry is denied `conflict`; line
   net and totals are overflow-checked. RBAC reuses `role_allows(..,
   "sale.order.place")` (foundation not edited). Repro:
   `test/01_unit/lib/nogc_sync_mut/enterprise_quote_spec.spl` (red before:
   no module; 6/6 green) — `it "an accepted quote books an order whose
   receivable equals the quote total"` (AR 6492 = quote gross);
   generalization `it "a quote at another rate and a two-line quote ..."`
   (9319; 14747 + 1064 = 15811). Sabotage (drop the draft-only rung and the
   already-accepted rung) -> 2 failed, restored -> 6/6.
   Review fix (PR #15821): the derived order key shared the caller-controlled
   idempotency namespace, so a prior command under `quote-accept:<q>:r<rev>`
   made `sale_place_order_taxed` replay it and the quote was marked accepted
   with no order, receivable or reservation. `quote_accept` now requires the
   result to name `<q>-R<rev>` and the order to exist with the quoted
   jurisdiction, else `conflict` (quote stays sent). Repro: `it "an accept
   whose order key was already used elsewhere ..."` (red, then green 7/7;
   sabotage of the check -> 1 failed). Every quote write is now checked and
   rolled back on failure; amounts use the 2^60 - 1 ceiling of sales_invoice
   (new probe: 1e15 x 1999 fits i64 but is refused).

## Still open (no owner)

| Gap | Where it would live | Probe | Unblock condition |
|-----|--------------------|-------|-------------------|
| multi-line quote cannot be accepted | `enterprise_sale/quote.spl` `quote_accept`, the `lines.len() != 1` rung (denies `invalid-record`) | RED, `@tag:in-development`: `enterprise_quote_multiline_accept_spec.spl` (AR 15811 expected) | the multi-line order owner below; then `quote_accept` places one order for all lines |
| a squatted order id blocks accept | `quote_accept` books order `<q>-R<rev>`; a caller who already placed an order under that id makes `sale_place_order_taxed` deny `invalid-record`, so the quote can never be accepted | not probed (record only) | an order-number allocator owned by the order path (see numbering row) |
| no reprice path after price/rate drift | `quote_accept` denies `conflict` when catalog price or tax rate changed since entry; revising copies the stale frozen price | not probed (record only) | `quote_revise` (or a reprice command) re-reads catalog price and rate into the new revision |
| customer-side accept not modelled | `quote_accept` is gated by the seller role (`sale.order.place`); no customer actor/portal | not probed (record only) | a customer identity + action in the RBAC registry |
| no multi-line sales order/invoice | `sale_place_order` takes ONE sku | not probeable: no API | order/invoice owner accepting lines with discount + tax, totals equal to the accepted quote |
| no gapless invoice numbering | ids are caller-supplied; uniqueness now enforced for orders only | not probeable: no allocator | per-tenant sequence allocator inside the posting UoW |
| no partial-payment command | `sale_pay_order` (goods_sale.spl:198) is all-or-nothing; the probe settles through `gl_post_pair` | green spec uses the GL seam | a guarded payment-allocation command |
| channel orders are imported untaxed | `enterprise_channel/channel_hub.spl:345` calls `sale_place_order` (no jurisdiction) | not probed: channel orders carry no ship-to jurisdiction | channel import maps the external order's ship-to to a jurisdiction and calls `sale_place_order_taxed` |

Proposed ADR-008 / `config/api/capability_owners.sdn` row (not edited here):
`sales_document` (quote/order/invoice lines, numbering) -> a single owner under
`src/lib/nogc_sync_mut/enterprise_sale/`, posting only via `enterprise_gl`.
