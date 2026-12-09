# Domain-pack SDK (WP-25) — open gaps

Date: 2026-12-09. Slice: `src/lib/nogc_sync_mut/domain_pack/manifest.spl`
(manifest loader/validator), proving vertical
`src/app/domain_packs/library_lending/` (pack.sdn + lending.spl), spec
`test/01_unit/app/universal_platform/domain_pack_sdk_spec.spl`.

## Gap 1 — no registry row for reservations/booking

- Where: `config/api/capability_owners.sdn` (no `reservation_booking` row);
  `src/app/domain_packs/library_lending/pack.sdn` `requires:` names it.
- Effect: validating library_lending against the LIVE registry yields
  `DPK-002 unknown capability reservation_booking`. The spec's end-to-end case
  validates against the live registry plus one explicitly labelled proposed
  row (`owners_with_proposed_rows`, path existence asserted).
- Unblock: owner adds
  `reservation_booking, owned, "src/lib/nogc_sync_mut/enterprise_booking/booking.spl", "src/lib/nogc_async_mut/enterprise_booking", D1`
  (the async tier dir holds only an `__init__.spl` re-export; owner to confirm
  it as a non-owner wrapper), then the spec
  helper drops the proposed row.

## Gap 2 — auth/RBAC policy and record store have no registry ids

- Where: `config/api/capability_owners.sdn`; validator
  `src/lib/nogc_sync_mut/domain_pack/manifest.spl` `domain_pack_validate`
  (DPK-003 only fires for registered ids).
- Effect: plan line 570 says a pack must not own its own auth/store; the
  validator refuses `app_session`, `db_server`, `search_fts` (registered) but a
  pack declaring `provides: [auth]` or `provides: [record_store]` passes,
  because no row exists to compare against. Not encoded as a red spec: the
  oracle needs the registry ids first, and inventing a hard-coded deny list in
  the validator would be a second source of truth.
- Unblock: owner adds rows, e.g.
  `access_policy, owned, "src/lib/nogc_sync_mut/enterprise_sale/foundation.spl", "-", D1`
  (`role_allows`/`session_valid`, used by every enterprise vertical) and
  `record_store, owned, "src/lib/nogc_sync_mut/enterprise_store/store.spl", "-", D1`.
  The existing DPK-003 rule then covers them with no code change.

## Gap 3 — workflow/invariant names are declarative only

- Where: `manifest.spl` `DomainPack.workflows` / `.invariants`.
- Effect: the manifest names workflows and invariants, but nothing binds a
  name to the function implementing it; the spec checks the binding by
  running `lend_copy` / `charge_late_fee` directly. A typo in `pack.sdn` is not
  detected. Integrations, documents, authorization map and test corpus (plan
  line 570) are not manifest fields yet.
- Unblock: a workflow-owner registry (the `workflow` capability has no row
  either) to which pack workflow names resolve.

## Gap 4 — `requires:` / `provides:` rejected as named-argument labels (seed)

- Where: seed parser (`src/compiler_rust/target/bootstrap/simple`), observed
  constructing `DomainPack(..., requires: x, provides: y)` in
  `src/lib/nogc_sync_mut/domain_pack/manifest.spl` (2026-12-09).
- Effect: `parse: function arguments: expected Comma, found Colon` — same class
  as the fixed `examples`/`and_then`/`auto` label bugs (contract keywords not
  accepted as labels). Worked around by naming the fields
  `required_caps`/`provided_caps`; the SDN keys stay `requires`/`provides`.
- Unblock: accept contract keywords as named-argument labels like the other
  soft keywords (`src/compiler_rust/parser/src/expressions/helpers.rs`), then
  rename the fields back.
