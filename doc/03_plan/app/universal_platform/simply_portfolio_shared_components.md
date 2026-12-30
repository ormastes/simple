# Shared components for the Simply portfolio (2026-12-30)

Status: design. Every gap, proposed id and SDK change below is **proposed, not implemented**.

Sources: the file findings were read in `ormastes/simple` at `origin/release/1.0.0` = `0f04ab9a10d`; paths in this repo stated as
existing were checked again at `382d328d7af`. Sibling repos: simple-erp `d6d80d0`, simple-payment `fd99126`, simple-ubs `8b402db`,
simple-engineering `0660d0c`, simple-medical `b128c98`, simple-drawable `3b78b1f`. Not checked: simple-ide, simple-caret-suite,
simple-restaurant, simple-os, simple-browser, simple-media-editor, slang. Paths prefixed with a repo name are in that repo and were not
re-checked here.
"GAP" means a grep over `src/lib` and `src/app` found no implementation.

## Repository groups and names

- Group rule: other repos import its code -> `lib`. Other repos call it as a service -> `infra`. Otherwise -> `app`.
- Slug: `simple-<group>-<name>`. Future organisation slug: `<group>-<name>`. The package id is the repo name.
- Existing repos keep their names.
- Private for now: `simple-app-insurance`, `simple-app-legal`, `simple-app-public-services`. The other 15 new repos are to be public.

## Feature tracking

Each repo's feature DB holds its own rows. The shared rows, `FR-SHARED-0001` to `FR-SHARED-0027`, are in this repo, in
`doc/08_tracking/feature/feature_db.sdn`.

## 1. Decisions

1. The business kernel stays in the SDK (`src/lib/nogc_sync_mut/enterprise_*`). New business repos build on it. They do not import simple-erp or simple-ubs.
   **Unproven:** that a repo outside `simple` can import `std.nogc_sync_mut.enterprise_*` has not been shown; no cloned repo does so.
2. Of the 18 new repos, one is a library: **communications**. Three are infrastructure services: **workflow, search,
   network-management**. The other 14 are apps. No additional repo is needed.
3. The workflow engine, the search engine and the geo maths go to the SDK. The three infra repos run them as services. Other repos use the
   SDK part directly, so no app needs to import an infra repo.
4. Two or more repos need PDF, DOCX/ODF, form schema and retry code that today sits only in an app or a frozen path. Each is extracted
   once to a new SDK path. No new repo copies it.
5. Existing SDK rows are not ready for every consumer. Section 4 lists the changes that must come first.

## 2. Rules

- A component used by two or more repos lives in the SDK or in a lib repo. Default: the SDK.
- An app repo never imports another app repo or an infra repo. Apps exchange versioned records (`src/lib/common/contracts/...`), files or service calls.
- A lib repo imports only the SDK and other lib repos. A provider adapter is chosen at the app's entry point.
- Each domain owns its rules (premium, trust ledger, grading, fare). Shared code owns the mechanism (posting, hold, transition, retry).
- Paths under `phase1_frozen` in `config/check/frozen_migrated_sources.sdn` must not be extended in `simple`. This covers `src/app/office`,
  `src/app/llm_caret`, `src/app/orchestrator`, `src/app/browser`, `src/app/ide`, `src/os`, `src/lib/nogc_async_mut/payment`,
  `examples/12_business/simple_erp` and `examples/06_io/restaurant_webapp`. Extend their destination repo, or extract to a new SDK path.
- The SDK owns the posting and stock code. The data still has one system of record per deployment, normally ERP (see section 9, item 5).
- Tier rule: pure code in `common/`; stateful store code in `nogc_sync_mut/` with a re-export in `nogc_async_mut/`.
- A repo that finds a missing shared function files it against the owner. It does not add a local version.

### Registry limits (`config/api/capability_owners.sdn`)

- **Do not add `gap` rows.** `test/01_unit/app/universal_platform/capability_owner_registry_spec.spl` asserts `gap_ids == []`, so one gap row turns it red.
- An `owned` row needs an existing path in `simple`. The ids in section 5 become rows only in the PR that implements them, with an ADR.
- A domain pack that `requires:` an unregistered id fails with DPK-002, and one that `provides:` a registered id fails with DPK-003.
- The registry cannot describe sibling repos. Lib-repo owners (payment, drawable, communications) belong in this document or in Simply.

### Boundaries for split families

The existing repo keeps "extend" work; the new repo gets only the new scope.

| Family | Stays | New scope |
|---|---|---|
| Supply chain | simple-erp: stock, allocation, replenishment | logistics: carriers, customs, landed cost, shipment exceptions |
| Factory | simple-engineering: virtual cell and simulation adapter | industrial: equipment, tags, alarms, historian, batch, HMI |
| Edge and robotics | simple-engineering: solver and scene donors | robotics: robot and world model, sensor replay, labelling (simulated only) |
| Flows | simple-erp and simple-caret-suite: their own flows; SDK: engine | workflow: designer, connector catalog, durable runner |
| Network | simple-os: OS network services | network-management: versioned policy, deploy, verify, rollback, site telemetry |
| Web | simple-browser: renderer; simple-ide: Forms app | web-builder: blocks, themes, publish, rollback |
| Travel | SDK `src/lib/nogc_sync_mut/enterprise_booking`: holds | travel: itineraries, fares, distribution adapters |
| Search | SDK: index, ranking and geo maths | search: ingest, places, tiles, query service |
| Communications | SDK: channel port and ledger | communications: provider adapters, templates, quotas |
| Translation | - | localization: glossary, translation memory, XLIFF, workbench |

## 3. Component table

Consumers use the short new-repo names; "ERP", "Payment", "Office", "Engineering", "Medical", "Caret", "Media" are existing repos.

### Business kernel

| Component | Owner today | Decision | Consumers | Do not reimplement |
|---|---|---|---|---|
| Tenant, actor, session, command envelope, Money | `src/lib/nogc_sync_mut/enterprise_sale/foundation.spl` | SDK; extend (P1, P2) | all business repos | Money type, denial reasons, session check |
| Journal / ledger | `src/lib/nogc_sync_mut/enterprise_gl/gl.spl` (`business_journal`) | SDK | insurance, legal, travel, marketplace, logistics, ERP, Payment | balanced posting, reversal, trial balance |
| Tax rates, FX | `src/lib/nogc_sync_mut/enterprise_tax/tax.spl`, `src/lib/nogc_sync_mut/enterprise_fx/fx.spl` | SDK mechanism; country packs in ERP | travel, marketplace, logistics, legal, insurance, ERP | rounding, effective rate, conversion |
| Pricing, quote, subscription | `src/lib/nogc_sync_mut/enterprise_pricing`, `src/lib/nogc_sync_mut/enterprise_sale/quote.spl`, `src/lib/nogc_sync_mut/enterprise_subscription` | SDK; premium and fare rules stay in the app | insurance, travel, marketplace, learning, web-builder | quote revisions, discounts, billing periods |
| Booking, hold, reservation | `src/lib/nogc_sync_mut/enterprise_booking/booking.spl` (`reservation_booking`) | SDK | travel, marketplace, learning, Medical, ERP | overlap rules, hold expiry, no-show |
| Inventory | `src/lib/nogc_sync_mut/enterprise_inventory/inventory.spl` (`inventory_stock`) | SDK | logistics, marketplace, plm, ERP | on-hand, reserve, issue |
| Shipment | `src/lib/nogc_sync_mut/enterprise_fulfillment/shipments.spl` (`shipment_fulfillment`) | SDK | logistics, marketplace, ERP | shipment states, over-delivery rule |
| Bill of materials, work order | `src/lib/nogc_sync_mut/enterprise_manufacturing` (minimal BOM) | SDK for ERP; exchange record is a GAP (proposed, not implemented) | plm, industrial, Engineering, ERP | BOM storage in ERP |
| Durable store, idempotency, outbox | `src/lib/nogc_sync_mut/enterprise_store/store.spl`, `src/lib/nogc_sync_mut/enterprise_store/records.spl`, `src/lib/nogc_sync_mut/enterprise_outbox/outbox_worker.spl` | SDK; extend outbox (P3) | all business repos, workflow, communications | key table, outbox table, dispatch loop |
| Business audit trail | `src/lib/nogc_sync_mut/enterprise_store/records.spl` (`audit_append`, `audit_verify_chain`) | SDK | all business repos | hash chain |
| Security audit log | `src/lib/nogc_sync_mut/security/audit_chain.spl` | SDK; separate purpose (log file) | security-console, network-management | same |
| Roles and grants | `foundation.role_allows` (frozen); `src/lib/nogc_sync_mut/enterprise_sale/rbac_registry.spl` (not wired) | SDK; extend (P1) | all | a private role table per repo |
| Contacts and parties | GAP (proposed, not implemented). `src/lib/nogc_sync_mut/enterprise_crm` has leads and opportunities only | SDK `party_contacts` | insurance, legal, travel, marketplace, logistics, public-services, learning, ERP | person/organisation record, dedupe |
| Consent and suppression | GAP (proposed, not implemented) | SDK `consent_ledger` | communications, marketplace, learning, public-services, ERP, Medical | opt-in, unsubscribe, purpose, revoke |
| Case or matter file | GAP (proposed, not implemented). `src/lib/nogc_sync_mut/enterprise_support/support.spl` is a helpdesk ticket with SLA | SDK `case_file`; support stays the ticket owner | legal, insurance, public-services, security-console | parties, per-case access, timeline, evidence links |

### Process and communication

| Component | Owner today | Decision | Consumers | Do not reimplement |
|---|---|---|---|---|
| State machine and approval | GAP (proposed, not implemented) as a reusable part. `src/lib/nogc_sync_mut/enterprise_expense` and `src/lib/nogc_sync_mut/enterprise_procurement` have fixed ones; `src/lib/nogc_async_mut/gen_statem.spl` is an actor trait | SDK `workflow_engine`; designer and runner in workflow | workflow, plm, legal, insurance, public-services, travel, logistics, industrial, security-console, ERP | versioned definitions, transition check, tiers, delegation |
| Retry and backoff | `src/lib/nogc_sync_mut/failsafe/circuit.spl` (breaker). Retry exists only in `src/lib/nogc_sync_mut/database/sql/retry.spl` and frozen `src/app/llm_caret/retry.spl` | SDK `retry_policy` in failsafe; move the generic part out of `src/lib/nogc_sync_mut/database/sql/retry.spl`, do not copy it | communications, workflow, travel, logistics, marketplace, Payment, Caret | backoff, jitter, circuit breaker |
| Job queue | `src/lib/nogc_async_mut/async/scheduler.spl` (`async_job_scheduler`, in process) | SDK; a durable queue comes later, use outbox first | workflow, search, localization, Engineering | scheduler, priorities |
| Notification ledger | `src/lib/nogc_sync_mut/enterprise_notifications/notifications.spl` (`pending -> sent` only) | SDK; extend (P4) | all apps | recipient/template rows |
| Channel contract | GAP (proposed, not implemented). `ChatTransportPort` exists only in frozen Caret messaging | SDK `message_channel_port` | communications, collaboration, Caret, ERP | channel trait, receipt states |
| Mail/SMS/chat provider adapters | `src/lib/nogc_sync_mut/smtp`, `src/lib/nogc_sync_mut/imap` (protocol, registered); chat adapters in Caret | **lib repo communications** | collaboration, travel, legal, learning, public-services, security-console, ERP | SMTP/IMAP/MIME; per-app SMS or chat clients |
| Event brokers | `src/lib/nogc_sync_mut/kafka`, `src/lib/nogc_sync_mut/mqtt`, `src/lib/nogc_sync_mut/stomp` | SDK | industrial, robotics, network-management, search | protocol code |
| Payment providers | simple-payment (lib) for adapters; `src/lib/nogc_sync_mut/enterprise_payment/payment.spl` for intents | existing lib repo | travel, marketplace, insurance, learning, ERP | gateways, vault, webhook check |
| Provider adapter contract | GAP (proposed, not implemented). Four separate shapes: `PaymentProvider`, `ChannelAdapter`, `ChatTransportPort`, gateway trait | SDK `provider_adapter_contract`: descriptor and result class only | all repos with providers | fixture/sandbox/live mode, capability list, retryable flag |

`src/lib/nogc_sync_mut/enterprise_channel/channel_hub.spl` is a sales-channel hub (listings and orders). marketplace uses it for feeds. It is not a message channel.
`src/app/simple_process_manager/approval_broker.spl` is an OS-level signed consent. It is not business approval.

### Identity and security

| Component | Owner today | Decision | Consumers | Do not reimplement |
|---|---|---|---|---|
| Sign-in | `src/lib/nogc_sync_mut/oauth`, `src/lib/nogc_sync_mut/oidc`, `src/lib/nogc_sync_mut/security/sso`, `src/lib/nogc_sync_mut/ldap`, `src/lib/common/saml` (paths exist; content not read) | SDK | all multi-user repos | OAuth, OIDC, PKCE |
| Business sessions | `src/lib/nogc_sync_mut/enterprise_session/session.spl` | SDK | all business repos | token issue and revoke |
| Secrets and keys | `src/lib/nogc_sync_mut/security/vault`, `src/lib/nogc_sync_mut/security/kms_provider.spl` (paths exist; content not read) | SDK | communications, workflow, network-management, travel | vault, envelope format |
| Redaction | `src/lib/common/redaction/secret_mask_v1.spl` (secrets only) | SDK; personal-data masking is a later extension | security-console, learning, legal, all logs | secret masks |

### Documents and content

| Component | Owner today | Decision | Consumers | Do not reimplement |
|---|---|---|---|---|
| Rich-text model, track changes | `src/lib/common/rich_text/attributed_text.spl`, `src/lib/common/rich_text/track_changes.spl` | SDK | collaboration, legal, localization, web-builder, Office | document model |
| Edit transactions | `src/lib/editor/document/transaction.spl` (`document_transactions`) | SDK | Office, web-builder, collaboration | undo, expected revision |
| Blob store | `src/lib/nogc_sync_mut/storage/immutable_store_v1.spl` | SDK; built for containers and SCV, so check its fit for attachments first | all with attachments | content addressing, GC |
| Document repository (metadata, revisions, retention, access) | GAP (proposed, not implemented) | SDK `document_repository` | collaboration, legal, public-services, plm, insurance, web-builder, Medical | versions, holds, retention |
| DOCX/ODF round-trip | `src/app/office/odf_ooxml.spl` (frozen; owner simple-ide) | extract to SDK `office_document_codec` | localization, legal, collaboration, Office | ZIP/XML parsing |
| PDF read/write | GAP (proposed, not implemented). simple-engineering: `drafting/pdf.spl` writes a one-page plot | SDK `pdf_core`; PDF workbench stays in Office | Office, Engineering, legal, insurance, public-services, logistics, Medical | object writer, xref, fonts |
| Form schema and validation | `src/app/office/database/form.spl` (frozen) | extract to SDK `form_schema`; Forms app stays in Office | web-builder, learning, public-services, workflow, Office | fields, conditions, validation |
| Co-editing merge | `src/compiler/80.driver/scv/db_reducer.spl` (`collaboration_sync`) | Imported today only as `compiler.driver.scv.*`, not `std.*`. Move to `src/lib/scv` before outside use (C1). Character-level merge is a GAP (proposed, not implemented), later | collaboration, Office, web-builder | CRDT field rules |
| Runtime text bundles | `src/lib/nogc_sync_mut/i18n/bundle.spl` | SDK; add plural rules when first needed | all | locale fallback |
| Glossary, translation memory, XLIFF | GAP (proposed, not implemented); one owner | localization repo | localization | - |
| Captions (WebVTT, SRT) | GAP (proposed, not implemented) | SDK `caption_codec` | localization, learning, Media | timing parser |

### Search, place and time

| Component | Owner today | Decision | Consumers | Do not reimplement |
|---|---|---|---|---|
| Full-text search in SQL | `src/lib/nogc_sync_mut/db/dbfs_engine/fts` (`search_fts`) | SDK | all apps with a store | BM25, trigram, fuzzy |
| Standalone index and ranking | `src/lib/common/search` (not registered) | SDK; ADR must fix the boundary with `search_fts` | search, collaboration, marketplace, legal | ranking, segments, top-k |
| Coordinates, distance, geohash, polygons | GAP (proposed, not implemented) | SDK `geo_core` | search, marketplace, logistics, travel, robotics, Engineering | projection and distance maths |
| Road-graph routing | GAP (proposed, not implemented). `src/lib/nogc_sync_mut/engine/ai/navmesh.spl` (also in the other two tiers) is A* over game polygons | SDK `geo_routing` | search, logistics, travel | shortest path |
| Tiles, places data, ingest | GAP (proposed, not implemented); one owner | search repo | search | - |
| Date arithmetic | `src/lib/common/date/calculate.spl` | SDK | all | day counts, weekdays |
| Time zones | GAP (proposed, not implemented). `src/lib/common/date/timezone.spl` is an empty placeholder | SDK `timezone_rules` | Office, travel, collaboration, learning, legal, logistics | zone data, DST policy |
| Recurrence and deadlines | GAP (proposed, not implemented) | SDK `calendar_recurrence` | Office, collaboration, learning, legal, Medical | repeat rules, exceptions, business days |
| iCalendar | GAP (proposed, not implemented) | SDK `icalendar_codec` | Office, collaboration, travel, learning | text format |

### Engineering, devices and evidence

| Component | Owner today | Decision | Consumers | Do not reimplement |
|---|---|---|---|---|
| Units | `src/lib/common/units` | SDK | plm, industrial, robotics, logistics, Engineering | unit catalog |
| Exact CAD geometry | simple-engineering: `src/engineering/core`, `partdown` | stay there until a second repo must import it | Engineering | plm and robotics exchange files instead |
| Scene graph, mesh | `src/lib/nogc_async_mut/engine/scene`, `src/lib/nogc_async_mut/engine/mesh_authoring` | SDK; authoring UI in simple-drawable (lib) | robotics, industrial, Media, Engineering | scene tree |
| Physics | `src/lib/nogc_async_mut/engine/physics` | SDK | robotics, games | solver, collision |
| Timestamped samples and replay | GAP (proposed, not implemented). `src/lib/nogc_sync_mut/replay` is a process debugger | SDK `sample_series` | robotics, industrial, network-management, Engineering | sample format, ordered replay |
| Time-series store | GAP (proposed, not implemented) | SDK `time_series_store`, after `sample_series` has two users | industrial, network-management, security-console | retention, downsampling |
| Modbus, OPC UA | GAP (proposed, not implemented); one consumer today | later. Begin in industrial; move to the SDK beside `src/lib/nogc_sync_mut/mqtt` when a second repo needs it | industrial | - |
| Log events, traces | `src/lib/nogc_sync_mut/log_event_v1.spl`, `src/lib/nogc_sync_mut/web_framework/tracing.spl` | SDK; collector later, with APP-OBS in Caret | all | span ids, traceparent |
| BOM and part exchange record | GAP (proposed, not implemented) | SDK `product_structure_contract` | plm, Engineering, ERP, industrial | separate BOM file formats |
| Evidence receipts | ormastes/simply: `data/project_proofs` (schema `project-proof-v1`, one per project revision) | stay in Simply; ormastes/simply: `scripts/project_proof.sh` admits receipts | all | new receipt format |
| Synthetic fixtures | each repo; simple-medical has the `SYN-` marker rule | no shared generator now; follow the marker rule | all | - |

`src/lib/common/structural/receipt` holds compute-stage receipts. It is not the portfolio evidence format.

## 4. Changes the SDK needs before consumers arrive (proposed, not implemented)

| Id | Feature | Finding (file read) | Needed change |
|---|---|---|---|
| P1 | FR-SHARED-0021 | `foundation.role_allows` has a fixed role list. `notifications`, `support` and `crm` each added a local `*_role_allows`. `rbac_registry.spl` says it is not wired | Accept an app-supplied grant table. The contract is frozen, so this needs an ADR |
| P2 | FR-SHARED-0022 | `reason_set()` is a closed list | Same ADR: decide how a new domain adds a reason |
| P3 | FR-SHARED-0023 | `DispatchTarget` in the outbox worker only has modes `ok`, `fail_all`, `fail_payload` | Add a real delivery seam. Without it communications and workflow cannot use the outbox |
| P4 | FR-SHARED-0024 | Notifications allow only `pending -> sent` and reuse the `sales` role | Add failed, delivered and bounced states and a consent check |
| P5 | FR-SHARED-0025 | Verticals read whole tables with `store_rows` and filter in code | Measure at realistic row counts before search, industrial or marketplace store data this way |
| P6 | FR-SHARED-0026 | `src/lib/nogc_sync_mut/enterprise_store/store.spl` uses the embedded SQL engine through `sqlite_sffi` and avoids UPDATE and WHERE. Its text still describes an older non-ACID emulation. simple-erp uses `PureDatabase` directly | Re-test the `acid` probe on the current engine, then decide whether the insert-only limits still apply |
| C1 | FR-SHARED-0027 | `collaboration_sync` lives in the compiler tree | Move it to `src/lib/scv`, or give it a `std` entry, before collaboration depends on it |

## 5. Proposed ids for the gaps (proposed, not implemented)

Each becomes an `owned` row only in the PR that implements it. An existing placeholder does not count. "First" is the repo that should drive the work.

| Id | Feature | Proposed path | First | When |
|---|---|---|---|---|
| `workflow_engine` | FR-SHARED-0001 | `src/lib/common/workflow` (rules), `src/lib/nogc_sync_mut/enterprise_workflow` (store) | workflow | first |
| `party_contacts` | FR-SHARED-0002 | `src/lib/nogc_sync_mut/enterprise_party` | ERP | first |
| `consent_ledger` | FR-SHARED-0003 | `src/lib/nogc_sync_mut/enterprise_consent` | communications | first |
| `retry_policy` | FR-SHARED-0004 | `src/lib/nogc_sync_mut/failsafe/retry.spl` | communications | first |
| `message_channel_port` | FR-SHARED-0005 | `src/lib/common/contracts/messaging` | communications | first |
| `provider_adapter_contract` | FR-SHARED-0006 | `src/lib/common/contracts/provider` | communications | first |
| `document_repository` | FR-SHARED-0007 | `src/lib/nogc_sync_mut/enterprise_document` | collaboration | first |
| `timezone_rules` | FR-SHARED-0008 | `src/lib/common/date/timezone.spl` (replace the placeholder) | Office | first |
| `calendar_recurrence` | FR-SHARED-0009 | `src/lib/common/date/recurrence.spl` | Office | first |
| `form_schema` | FR-SHARED-0010 | `src/lib/common/form` | web-builder | second |
| `case_file` | FR-SHARED-0011 | `src/lib/nogc_sync_mut/enterprise_case` | legal | second |
| `pdf_core` | FR-SHARED-0012 | `src/lib/common/pdf` | Office | second |
| `office_document_codec` | FR-SHARED-0013 | `src/lib/nogc_sync_mut/office_codec` | Office | second |
| `geo_core` | FR-SHARED-0014 | `src/lib/common/geo` | search | second |
| `geo_routing` | FR-SHARED-0015 | `src/lib/common/geo/routing.spl` | search | second |
| `icalendar_codec` | FR-SHARED-0016 | `src/lib/common/icalendar` | Office | second |
| `sample_series` | FR-SHARED-0017 | `src/lib/common/sample_series` | robotics | second |
| `product_structure_contract` | FR-SHARED-0018 | `src/lib/common/contracts/product` | plm | second |
| `caption_codec` | FR-SHARED-0019 | `src/lib/common/media/caption.spl` | localization | second |
| `time_series_store` | FR-SHARED-0020 | `src/lib/nogc_sync_mut/db/time_series` | industrial | later |

Paths that already exist and could be registered as `owned` now, after ADR review: `business_foundation` (`src/lib/nogc_sync_mut/enterprise_sale/foundation.spl`),
`business_audit_trail` (`src/lib/nogc_sync_mut/enterprise_store/records.spl`), `outbox_delivery` (`src/lib/nogc_sync_mut/enterprise_outbox/outbox_worker.spl`), `notification_ledger`
(`src/lib/nogc_sync_mut/enterprise_notifications/notifications.spl`), `support_ticket` (`src/lib/nogc_sync_mut/enterprise_support/support.spl`), `text_bundles` (`src/lib/nogc_sync_mut/i18n/bundle.spl`).

## 6. Near-duplicates found

| Where | Finding | Proposed action |
|---|---|---|
| simple-erp and simple-ubs | In both repos, `src/dimensions/*` (8 files) and `src/kernel/{commit_loop,event_log,projection}.spl` are the same code; the only differences are `pub` and `len`/`length`. `units/money.spl` in those repos really differs: ERP treats an empty currency as neutral in addition, UBS rejects it, and UBS adds error text and nominal ids | Keep one copy. Owner decision: retire simple-ubs, or make it the lib and let ERP use it |
| simple-erp and the SDK | No `std` enterprise import found. ERP has its own books, store, idempotency, audit, roles and Money, plus in-memory CRM, reservation, inventory and support lanes | Freeze new kernel features in ERP. New rows build on `src/lib/nogc_sync_mut/enterprise_*`. Compare behaviour and storage (P6) before moving simple-erp: `src/server/books.spl` |
| Money | SDK `Money(amount_cents, currency)`, ubs/erp `Money(currency, minor)`, payment `Amount(cents, currency)` | SDK type is the exchange type; convert at the edge |
| simple-payment and the SDK | `src/lib/nogc_async_mut/payment` is the frozen donor: simple-payment: 16 of 18 shared files are identical; `card_types` and `card_validator` differ | Follow the existing split plan; change only simple-payment |
| simple-payment and the SDK | simple-payment: `store/subscription.spl` and `store/checkout.spl` overlap `src/lib/nogc_sync_mut/enterprise_subscription` and `src/lib/nogc_sync_mut/enterprise_storefront`; `gateway/circuit_breaker.spl` there overlaps `src/lib/nogc_sync_mut/failsafe/circuit.spl` | SDK owns order and billing state; Payment owns tender and dunning |
| Inside the SDK | `src/lib/common/search` and `src/lib/nogc_sync_mut/db/dbfs_engine/fts` both implement an inverted index and BM25 | ADR on the boundary |
| Registry and ADR-008 | `doc/04_architecture/adr/ADR-008-capability-owner-tier-duplicates.md` names `src/lib/scv/db_reducer.spl`, which is missing. The registry path `src/compiler/80.driver/scv/db_reducer.spl` exists | Resolve with C1: move the code, or correct the ADR |
| Chat rooms | Caret messaging has rooms and message services; collaboration plans channels | collaboration owns human team chat, Caret owns agent rooms; both use `message_channel_port` |

## 7. Dependency diagram

```mermaid
flowchart TD
    APP["14 new apps, ERP, Office, Medical, Engineering"] --> LIB["Lib repos: communications, payment, drawable"]
    APP --> SDK["Simple SDK: enterprise_*, workflow, documents, search, geo, date, contracts"]
    LIB --> SDK
    INFRA["Infra services: workflow, search, network-management"] --> SDK
    INFRA --> LIB
    APP -. "service call or versioned record" .-> INFRA
    LIB --> EXT["External providers"]
    ALL["All repos"] -. "receipts" .-> SIMPLY["Simply catalog"]
```

## 8. Per new repo (planned)

"Kernel" = foundation, durable store, outbox, business audit, sessions, `party_contacts` (proposed, not implemented). Proposed ids in this table are not implemented. A link may not resolve
until the repo is published.

| Repo | Group | Components consumed | What it owns itself |
|---|---|---|---|
| [simple-app-collaboration](https://github.com/ormastes/simple-app-collaboration) | app | kernel, `document_repository`, rich text, `collaboration_sync`, `message_channel_port`, communications, `calendar_recurrence`, `src/lib/common/search` | Team channels, meeting rooms, shared drive and portal, including membership and external sharing rules |
| [simple-infra-search](https://github.com/ormastes/simple-infra-search) | infra | `src/lib/common/search`, `search_fts`, `geo_core`, `geo_routing`, job scheduler, kafka | Ingest pipelines, places data, map tiles, the query service and its browser adapter |
| [simple-infra-workflow](https://github.com/ormastes/simple-infra-workflow) | infra | `workflow_engine`, outbox, `retry_policy`, `form_schema`, vault, `provider_adapter_contract`, communications | The visual designer, connector catalog, durable runner and run history |
| [simple-infra-network-management](https://github.com/ormastes/simple-infra-network-management) | infra | roles, security audit log, vault, `sample_series`, `time_series_store`, mqtt | Versioned routing, firewall and access policy, with deploy, verify and rollback, and site telemetry |
| [simple-app-security-console](https://github.com/ormastes/simple-app-security-console) | app | `case_file`, `workflow_engine`, security audit log, redaction, log events, communications | Defensive event intake, correlation rules, alert explanation and investigator timeline |
| [simple-app-logistics](https://github.com/ormastes/simple-app-logistics) | app | kernel, inventory, shipment, journal, FX, tax, `geo_routing`, `workflow_engine`, `pdf_core`, `provider_adapter_contract` | Carrier and customs adapters, landed cost and shipment exceptions; stock, allocation and replenishment stay in simple-erp |
| [simple-app-insurance](https://github.com/ormastes/simple-app-insurance) (private for now) | app | kernel, quote, journal, `case_file`, `workflow_engine`, `document_repository`, `pdf_core`, payment | Policy versions, premium assumptions, coverage and claim rules |
| [simple-app-marketplace](https://github.com/ormastes/simple-app-marketplace) | app | kernel, `src/lib/nogc_sync_mut/enterprise_channel`, `src/lib/common/search`, `geo_core`, booking, pricing, `consent_ledger`, payment | Listing schema by vertical, feed validation, moderation and lead routing |
| [simple-app-travel](https://github.com/ormastes/simple-app-travel) | app | kernel, booking, quote, journal, FX, `timezone_rules`, `workflow_engine`, payment, communications | Multi-segment itinerary, fare and rate-plan rules, rebooking and distribution adapters |
| [simple-app-legal](https://github.com/ormastes/simple-app-legal) (private for now) | app | kernel, `case_file`, `document_repository`, `calendar_recurrence`, journal, `src/lib/nogc_sync_mut/enterprise_project` time entries, `office_document_codec`, `src/lib/common/search` | Matter rules, court deadlines, trust-account limits and citation-linked research |
| [simple-app-public-services](https://github.com/ormastes/simple-app-public-services) (private for now) | app | kernel, `case_file`, `form_schema`, `workflow_engine`, `document_repository`, `consent_ledger`, `pdf_core`, communications | Service catalog, request eligibility rules, retention schedules and the assisted path |
| [simple-app-plm](https://github.com/ormastes/simple-app-plm) | app | kernel, `document_repository`, `workflow_engine`, `product_structure_contract`, units | Part revisions, effectivity, change orders and release hand-off to ERP |
| [simple-app-industrial](https://github.com/ormastes/simple-app-industrial) | app | `sample_series`, `time_series_store`, mqtt, `workflow_engine`, security audit log, units, scene | Equipment registry, tags, alarms, batch states, historian, HMI operator screens and the first Modbus/OPC UA adapters |
| [simple-lib-communications](https://github.com/ormastes/simple-lib-communications) | lib | `message_channel_port`, `provider_adapter_contract`, outbox, notification ledger, `consent_ledger`, `retry_policy`, vault, smtp | Mail, SMS and chat provider adapters, templates, quotas and delivery-receipt reconciliation |
| [simple-app-localization](https://github.com/ormastes/simple-app-localization) | app | text bundles, rich text, `office_document_codec`, `caption_codec`, job scheduler; slang by service call | Glossaries, translation memory, XLIFF, placeholder checks and the translator workbench |
| [simple-app-learning](https://github.com/ormastes/simple-app-learning) | app | kernel, booking, `form_schema`, `calendar_recurrence`, `caption_codec`, `consent_ledger`, communications | Courses, enrolment, attempts, grading and de-identified progress reports |
| [simple-app-web-builder](https://github.com/ormastes/simple-app-web-builder) | app | kernel, rich text, `document_transactions`, `document_repository`, `form_schema`, web rendering in the SDK | Page blocks, themes, preview, site publishing and rollback |
| [simple-app-robotics](https://github.com/ormastes/simple-app-robotics) | app | scene, physics, `sample_series`, units, `geo_core`, mqtt; Engineering by file exchange | World and robot models, sensor labelling, ROS-style adapters and trajectory comparison; simulated only |

## 9. Open decisions

1. Owner: retire simple-ubs or make it the shared business lib. This plan assumes the SDK stays the owner.
2. Owner: approve one ADR for P1 and P2. Every new business repo depends on it.
3. Confirm the PDF, calendar and DOCX donors in simple-ide before extraction. That repo may be ahead of the frozen copy read here.
4. Check simple-restaurant against `src/lib/nogc_sync_mut/enterprise_restaurant`; this comparison was not made.
5. Owner: do insurance, legal and travel keep their own `src/lib/nogc_sync_mut/enterprise_gl` store, or send a versioned posting record to ERP? The intent so far is to share the ERP ledger.
   Proposed: ERP is the record when it is installed; otherwise the app keeps a local store.
6. Confirm on a released SDK that an outside repo can import `std.nogc_sync_mut.enterprise_*`. No cloned repo does so today.
