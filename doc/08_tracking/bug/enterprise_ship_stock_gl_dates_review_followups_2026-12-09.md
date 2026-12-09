# Enterprise ship-stock / GL posting-date review follow-ups (2026-12-09)

Source: review of PR #15796 (GL posting dates + dispatch consumes reserved stock).

## Fixed in PR #15796

| Defect | Fix | Specs |
|--------|-----|-------|
| `shipment_create_from` (`src/lib/nogc_sync_mut/enterprise_fulfillment/shipments.spl`) accepted a known ship id under a fresh key; status is last-event-wins, so a dispatched shipment reopened to `pending` and a second dispatch issued its stock again | fresh-key create of a known id -> `conflict` (hcm_hire shape); replay of the original key still `duplicate-key` | `enterprise_ship_stock_issue_spec.spl` REQ-WP26-GAP2-005 (repro), -006 (generalisation) |
| `gl_reverse_at` accepted an epoch earlier than the original's posting date (Nov-15 reversal of a Dec-5 entry made November's as-of balance -5000) | `gl_post_entry` (`src/lib/nogc_sync_mut/enterprise_gl/gl.spl`) denies `invalid-record` `<id>:reversal-before-original`; same second allowed; undated original not compared | `enterprise_gl_posting_date_spec.spl` REQ-WP26-GAP1-008 (repro), -009 (generalisation) |
| a replay of a dated post after its period closed was denied `invalid-transition` | idempotency check now precedes the period check | REQ-WP26-GAP1-006 (extra step) |
| `shipment_dispatch` ignored the results of its event/outbox/audit/idempotency inserts after the stock issue | any failure rolls back and denies `store-error` | covered by existing specs (no fault-injection seam) |

Undated `gl_reverse` of a dated entry (documented, unchanged): the reversal is
undated, counted in `undated_lines`, and never netted into an as-of balance.

## Recorded only (open)

1. **Pooled reservations carry no order reference.** `stock_reserve`
   (`src/lib/nogc_sync_mut/enterprise_inventory/inventory.spl:144`) appends an
   un-keyed reservation; `stock_issue_reserved` (`:209`) consumes from the pool,
   so one shipment can eat another order's reservation, and cancelling a
   stock-linked pending shipment has no reservation of its own to release (the
   reviewer's "cancel releases reservation" item depends on this).
   Unblock: reservation rows keyed by order/ship ref, and a release command.
2. **File-backend `uow_rollback` is a no-op**
   (`src/lib/nogc_sync_mut/enterprise_store/store.spl:182-187`): on the
   append-only file backend a failed `gl_posting_dates` insert after the
   journal lines (`gl_append_lines_at`, gl.spl) leaves undated journal lines;
   likewise a failed dispatch event after `stock_issue_reserved`.
   Unblock: a real file-backend rollback (truncate to the UoW start offset).
3. **`stock_issue_reserved` is exported without session/RBAC**
   (`inventory.spl:222`), an internal seam like `gl_post_pair`. Unblock: a
   module-private export mechanism or a guarded wrapper for external callers.
