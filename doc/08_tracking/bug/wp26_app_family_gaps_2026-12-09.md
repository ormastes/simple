# WP-26 application-family packs — owner gaps (2026-12-09)

Two §15 application families were assembled as domain packs from existing
owners only (`src/app/domain_packs/personal_finance/`,
`src/app/domain_packs/logistics_inventory/`). Where a workflow step has no
owner, the step was NOT built; the scenario stays red as an in-development spec.

## Gap 1 — journal has no posting date (personal finance month-end)

- Where: `src/lib/nogc_sync_mut/enterprise_gl/gl.spl:88` (`gl_setup`: the
  `journal` table is `tenant_id, order_id, account, side, amount_cents`) and
  `gl.spl:336` (`gl_append_lines` writes no date). `gl_post_pair`
  (`gl.spl:362`) uses `posted_at_epoch` only for the period lock. The same
  limitation is documented in `src/lib/nogc_sync_mut/enterprise_finance/reporting.spl`
  ("Known limitation").
- Effect: the monthly reconciliation report can only use the as-of-now
  checking balance. Reconciling November after a December posting reports a
  difference of −90000 cents instead of 0, and ledger items posted in the month
  but absent from the bank statement (uncleared items) cannot be listed.
- Red spec: `test/01_unit/app/universal_platform/personal_finance_month_end_spec.spl`
  (`@tag:in-development`; measured: `expected 170000 to equal 260000`,
  `expected -90000 to equal 0`).
- Unblock: the store/GL owner adds a per-row posting epoch to the journal (a
  migration owned by the GL lane) and an as-of balance read
  (`gl_account_balance_as_of(store, tenant, account, epoch)`); the pack then
  passes the statement's month-end epoch. Promote the spec when it passes.
- **Status (2026-12-10): CLOSED.** The GL owner gained posting dates
  (`gl_post_at`, `gl_posting_dates` sidecar) and the session-checked as-of read
  `gl_account_balance_as_of_read` in #15796. The pack now records with
  `record_{opening_balance,income,expense}_at` (`gl_post_at`) and reconciles
  with `reconcile_month_as_of(..., as_of_epoch)`; an undated posting is not
  guessed into the month (reported in `ReconciliationReport.undated_lines`,
  blocks `reconciled`). Spec promoted, tag removed: 2/2 green (red under
  sabotage — as-of branch disabled — 0/2). The spec's calls moved to the dated
  API; the oracle (ledger 260000, difference 0) is unchanged. Still open:
  uncleared-item listing (dated ledger items absent from the statement).

## Gap 2 — shipping never consumes stock (logistics on-hand count)

- Where: `src/lib/nogc_sync_mut/enterprise_inventory/inventory.spl:17-31`
  (movement reasons are only `inv-receive`, `inv-reserve`, `inv-adjust`; no
  issue / reservation-release movement) and
  `src/lib/nogc_sync_mut/enterprise_fulfillment/shipments.spl:119-204`
  (create / dispatch / deliver never touch `inv_moves`, and `shipment_create`
  does not check stock or a reservation).
- Effect: receive 10 → reserve 4 → ship 4 leaves on_hand 10, reserved 4,
  available 6 (oracle: 6 / 0 / 6). An admin `stock_adjust(-4)` is not a
  substitute: it is an audited correction, and the reservation would stay
  outstanding (available 2).
- Red spec: `test/01_unit/app/universal_platform/logistics_ship_on_hand_spec.spl`
  (`@tag:in-development`; measured: `expected 10 to equal 6`,
  `expected 4 to equal 0`).
- Unblock: the inventory owner adds a guarded `stock_issue` (an `inv-issue`
  movement that lowers on-hand and consumes the matching reservation), and the
  fulfillment owner (or the pack's `ship_order`) calls it at dispatch. Promote
  the spec when it passes.
- **Status (2026-12-10): CLOSED.** #15796 added `stock_issue_reserved`
  (`inv-issue`) and `shipment_create_at`, whose dispatch issues the reserved
  quantity. The pack's `ship_order` now takes a `location` and creates through
  `shipment_create_at`; `logistics_ship_on_hand_spec.spl` promoted (on-hand 6,
  reserved 0, available 6), red under sabotage (`shipment_create` restored).
- **Retry safety (2026-12-10).** On the acid=false file backend a write fault
  after dispatch's `inv-issue` append could leave stock issued with the
  shipment still `pending`; a fresh-key retry then consumed a second order's
  reservation (or, with an exact reservation, was refused
  `insufficient-stock` forever). `stock_issue_reserved`
  (`enterprise_inventory/inventory.spl`) is now idempotent on
  (tenant, ref_id): an existing `inv-issue` row for the ship id returns true
  without inserting. `StoreFaults` only guards `buffered_commit` and is not on
  the dispatch path, so the specs rebuild the stranded state directly:
  `enterprise_ship_stock_issue_spec.spl` "a dispatch retried after a write
  fault issues stock once" (REQ-WP26-GAP2-007 reproduction, -008
  generalization: exact reservation + a different ship id is not excused);
  red 6/8 with the check disabled, green 8/8. Not closed: dispatch itself is
  still not atomic on that backend (an event row without its idempotency row
  remains possible); that needs the buffered UoW on the dispatch path.

## Gap 3 — inventory has no session-checked read

- Where: `src/lib/nogc_sync_mut/enterprise_inventory/inventory.spl:85-110`
  (`stock_on_hand` / `stock_reserved` / `stock_available` take a bare
  `tenant_id`; unlike `enterprise_gl.gl_account_balance` there is no
  session-gated variant).
- Effect: any caller of the owner can read any tenant's stock. The pack's
  `count_on_hand` gates itself (session_valid + `proc.po.receive`) and reads
  with the session's tenant; spec `logistics_inventory_pack_spec.spl`
  "refuses the stock count to a viewer and to a session of another tenant".
- Unblock: the inventory owner adds a session-checked read; the pack then
  calls it instead of gating locally.

Also (CLOSED 2026-12-10): the GL owner now has the read-only
`gl.journal.read` action, and `reconcile_month` / `reconcile_month_as_of` gate
on it instead of the posting grant. Today only finance and admin hold it (both
can also post); a read-only bookkeeping role would be a `gl_role_allows` change
in the GL owner.

## Ownership note (for ADR-008 follow-up)

`inventory_stock` was registered as owned by `enterprise_inventory/inventory.spl`.
`enterprise_warehouse/warehouse.spl` keeps bin-level lots; its docstring
already defers aggregate on-hand to `enterprise_inventory`.

CLOSED 2026-12-10 (owner decision): `enterprise_transfer/transfer.spl` no
longer keeps its own ledger. The private `xfer_moves` / `xfer_transfers`
tables and their folds are deleted; dispatch and receive each post one
issue/receipt pair through the inventory owner's new `stock_move` seam
(`inv-move` rows; source -> `in-transit:<dest>` -> destination), and
`location_on_hand` / `transfer_status` / `transfer_route` read the owner
(`stock_on_hand`, `stock_move_route`). Moves only available stock; idempotent
on the transfer id with the sku/location/qty matching rule of the stock-issue
replay fix (PR #15825, mirrored because it was not merged). Spec
`enterprise_transfer_inventory_owner_spec.spl` (red 0/4 before, green 7/7;
`enterprise_transfer_spec.spl` 6/6 with unchanged oracles). Rows a store
still holds in the legacy `xfer_*` tables are imported into the owner by
`xfer_setup` (`xfer_legacy_import`, idempotent per row ref); an unimportable
row makes setup return false and is named, never dropped. `in-transit:`
locations are reserved: only `stock_move` writes them; receive, reserve,
adjust, issue and `shipment_create_at` refuse them. Proposed ADR-008 row change:
`enterprise_transfer` becomes a non-owner consumer of `inventory_stock`.

## Fixed in this change

- DPK-007 bypass: an indented repeat of a pack key (`provides: []` then
  `  provides: [search_fts]`) overrode the first value without a duplicate
  refusal, because `_top_level_keys` skipped indented lines
  (`src/lib/nogc_sync_mut/domain_pack/manifest.spl:~73`). Keys are now read
  from trimmed lines. Spec: `domain_pack_sdk_spec.spl` step "An indented repeat
  of a key is refused too" (red before: only the DPK-003 for search_fts was
  reported; green after).
- False DPK-007 from a quoted continuation item containing a colon
  (`provides: [\n  "a: b",\n  "a: c"\n]`): text before the colon is now a key
  only if it has no quote, space, `[` or `,`. Spec: `domain_pack_sdk_spec.spl`
  step "A quoted list item containing a colon ..." (red before: 1 DPK-007).
