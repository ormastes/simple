# simple-payment: Phase 1 frozen handoff (legacy source retained until Phase 2)

Status 2026-12-16 (**Phase 1 frozen**; enforced by `push-frozen-migrated-sources`). No `.gitmodules` or tree-mode change, and legacy sources + `config/build/carbon_lib_packs.sdn` stay intact for Phase 1.

## Identity
- Canonical path (legacy frozen): `src/lib/nogc_async_mut/payment` (`release/1.0.0` at `3b2f68390a7fe343dfd8b7dcce7f36a4a206ac4a`; declared submodule in `.gitmodules:29`, stored as `040000` tree; Carbon pack `simple_nogc_async_mut`, semantic unit `std-enterprise`).
- Destination canonical repo: https://github.com/ormastes/simple-payment (PR `#1`, `main` at `7f940336ff89058b9eb324b6380150c294c9f294`, M5–M7 preserved + `release/1.0.0` reconciled).
- Owner: ormastes (all history authored as ormastes).
- License: Apache-2.0 (`LICENSE` added in destination; parent is Apache-2.0).
- Package manifest: `package.sdn` (`id: simple-payment`, `version: 0.1.0`, `runtime_profile: nogc_async_mut`).
- Architecture: MDSOC+, SFM Trusted module, pure Simple.

## Public import / ABI names
Import root: `std.nogc_async_mut.payment.src.<capsule>.<file>`. Capsules:
- `gateway/`: `Gateway` trait, `Amount`, `PaymentStatus`, `PaymentResult`, `AuthorizeRequest/CaptureRequest/RefundRequest/VoidRequest/ChargeRequest/TokenizeRequest/TokenizeResult`, connectors btcpay/paypal/stripe/local, `circuit_breaker`, `connector_registry`, `webhook_handler`.
- `vault/`: `Vault` trait, `VaultToken`, `StoreRequest`, `VaultResult`, `MemoryVault`/`new_memory_vault`, `encrypted_vault`.
- `card/`: `CardBrand`, `CardNumber`, `CardExpiry`, `CardToken`, `PaymentIntent`, `luhn_check`, `detect_brand`, `mask_card_number`, `validate_expiry`, `extract_last4`, card-reader trait.
- `agent/`: `payment_tool`, `cli_payment`. `sfm/payment_sfm`.

No ABI/extern surface. FINDING: no declaration in `src/**` is marked `pub`/`export`, so cross-module use fails (see consumer fixture). `src/mod.spl` only has `use std.io_runtime` plus comments, so there is no aggregate public entry point either.

## Census of parent callers
Path/import grep over `src scripts examples` (docs excluded) finds no `.spl` importer outside the dir itself:
- `src/app/devhub/messenger/schema_profile.spl` mentions payment (check import vs text before extraction)
- `src/lib/unit_manifests/enterprise/simple.sdn`, `src/lib/source_inventory.lock` (manifest/inventory)
- `scripts/check/use_target_resolves_baseline.txt`: about 20 baselined MEMBER_MISSING/NOT_VISIBLE rows for `std.json` and `std.nogc_sync_mut.http_client` used by btcpay/paypal/stripe/webhook/encrypted_vault
- docs: `doc/07_guide/language/simple_language.md:251` (+ `_kr`), `doc/01_research/{domain,local}/simple_erp.md`, `doc/04_architecture/simple_erp.md`, `examples/12_business/simple_erp/doc/feature_plan.md:35`
- Different module, not part of this extraction: `src/lib/nogc_sync_mut/enterprise_payment` (used by `test/03_system/app/enterprise/payment_boundary_spec.spl`).

## Build / test
```
bin/simple test src/lib/nogc_async_mut/payment/test/<name>_spec.spl   # agent card circuit_breaker gateway local_gateway sfm vault webhook
bin/simple run examples/consumer/payment_consumer.spl                 # external-consumer fixture
```

## Baseline results (real; `bin/simple.exe` = Rust bootstrap seed, 38403072 bytes, built 2026-12-07)
Every spec: `outcome=ERROR executed=0 passed=0 failed=0`, because the seed rejects current stdlib source:
`unknown decorator @representation_boundary on function file_read_borrowed_bytes` (`bin/simple test` fails earlier with the same error at `src/app/test_runner_new/test_runner_client.spl:9`).
Declared counts (lower bound): agent 8, card 22, circuit_breaker 8, gateway 12, local_gateway 14, sfm 9, vault 9, webhook 13 = 95 examples, 0 executed.
Also blocked, same cause: `test/03_system/app/enterprise/payment_boundary_spec.spl` (7 declared).
No pass/fail baseline is obtainable until a binary that knows `@representation_boundary` is deployed. Extra gap: in-tree specs redefine `CardBrand`, `CardReadResult`, etc. locally (card_spec.spl) instead of importing the module, so a green run would not prove the library itself.

## Consumer fixture
`examples/consumer/payment_consumer.spl` imports `std.nogc_async_mut.payment.src.card.card_validator.{...}` only. Run result: the module path resolves, then the semantic check fails: `private fn luhn_check/detect_brand/mask_card_number/validate_expiry/extract_last4 ... is not visible; mark it pub or export it`. Expected output once the API is public: `payment_consumer: PASS`. The fixture is committed in this EXPECTED-FAIL state on purpose (header comment says so); it is not a `_spec.spl` and sits outside the `src`/`test` roots scanned by `check-use-target-resolves.shs`, so no test lane or CI gate runs it. It is run by hand only, as the acceptance probe for blocker #1.

## Phase 1 Handoff & Standalone Verification (`2026-12-16`, `rc-1.0.0-rc.74` `linux-aarch64`)
- Reconciled upstream (`7f940336ff89058b9eb324b6380150c294c9f294`): preserved all 15 M5–M7 files, reconciled `release/1.0.0` struct/cast/mut fixes, added `use card_types.{CardBrand}` in `src/card/card_validator.spl`, `LICENSE`, `package.sdn`, `doc/05_design/payment_public_api_decision.md`, `doc/08_tracking/README.md`, `.gitignore`, and `test/public_api_spec.spl`.
- Standalone SDK proofs (`simple-bootstrap 1.0.0-rc.1`, `rc-1.0.0-rc.74`):
  - `bin/simple compile <dest>/src/card/card_validator.spl --format=smf -o /tmp/.../pay_validator.smf` -> **PASS** (`exit 0`, 74/74 modules, `sha256: 8965d1c2880c3e0ac91ad8a7e946a0c77e5036ab349753b5b6f77c9931f66e13`).
  - Separate external consumer project (`/tmp/repo-split-20261216/payment-consumer-proof/main.spl` importing `CardBrand`, `luhn_check`, `detect_brand`, `mask_card_number`, `validate_expiry`, `extract_last4`) -> **PASS** (`exit 0`, 75/75 modules, `sha256: 3b12f260bad442ed577b43d7340ac3817ef3af0cecb85fabe36d9b999853032e`).
  - Deliberate failing consumer probe (`luhn_check("4111111111111111", 99)`) -> **FAIL as expected** (`exit 1`, HIR lowering error).
- Remaining Phase 2 blockers:
  1. `simple_registry` (`9650bee`) public index/install endpoints are pending and Stage-4 `simple spm` / external-checkout `native-build` SCV admission is not yet deployed on `linux-aarch64`.
  2. Carbon C1–C3 + baseline pruning (`scripts/check/use_target_resolves_baseline.txt` 47 rows, `src/lib/unit_manifests/enterprise/simple.sdn`, `doc/06_spec/*_spec.md` coupled to `test/*_spec.spl`) execute in the Phase 2 cutover PR after one RC observation cycle.

## Intended integration mode: pinned submodule
Reason: `.gitmodules` already declares it with a standalone repo; no parent importers (zero coupling to cut); independent release cadence (VERSION 0.1.0). Package+docs is the fallback if the `std.json`/`http_client` imports must stay parent-internal. Preconditions before converting the tree to a gitlink: (1) sync content (below), (2) add `pub`/export surface, (3) add LICENSE, (4) a working binary for a real spec baseline, (5) owner approval.

## Diff vs standalone repo (CR-normalized, file level; counts exclude this PROJECT.md)
Committed blobs are LF (`.gitattributes` sets `eol=lf`); CR appears only in a Windows worktree checkout, hence the normalisation.
- Parent 32 files, upstream 47. Upstream-only (15): `hw_terminal/summary.txt`, `mcp_tools/summary.txt`, `store/summary.txt`, `src/hw/{emv_reader,magstripe_reader,nfc_reader,p2pe}.spl`, `src/mcp/{authz_flow,payment_tools,rate_limiter}.spl`, `src/store/{checkout,subscription}.spl`, `test/{hw_terminal,mcp_tools,store}_spec.spl` (upstream M5 HW terminal, M6 MCP tools, M7 web store, commit `72345b1`). Parent-only: none.
- 24 shared files differ in content: all of `src/agent`, `src/card`, `src/gateway/*`, `src/vault`, and 8 `test/*_spec.spl`. Sample: parent drops the `val` keyword on struct fields (`cents: int` vs upstream `val cents: int`), a parent-side mechanical rewrite. Unchanged: `src/sfm`, `src/mod.spl`, docs, README, VERSION, FILE.md.
- So the parent is both behind (M5-M7 missing) and divergent (field syntax). Reconcile upstream-first, then decide the `val` syntax, before any gitlink conversion.
