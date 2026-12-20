# Payment library public API decision (extraction blocker #1)

Date: 2026-12-11 · Updated: 2026-12-16 · Status: **Phase 1 verified (SMF compile + external consumer)** (`rc-1.0.0-rc.74` `linux-aarch64` compiled `card_validator.spl` and external consumer `main.spl` cleanly to `.smf`, exit 0; deliberate bad-arity consumer failed exit 1; runtime execution & `spm` install remain Phase 2 pending Stage-4 CLI + public registry endpoint)
Library: `src/lib/nogc_async_mut/payment` (frozen Phase 1; canonical destination `ormastes/simple-payment` @ `7f940336ff89058b9eb324b6380150c294c9f294`)

## Current exports

None. No declaration under `src/**` carries `pub`/`export`; `src/mod.spl` holds only
`use std.io_runtime` and comments. In-tree consumers: none (no `.spl` file outside the
library imports `std.nogc_async_mut.payment`). The only consumer is the hand-run probe
described in `PROJECT.md`, which imports
`std.nogc_async_mut.payment.src.card.card_validator.{...}` and fails with
`private fn luhn_check/... is not visible; mark it pub or export it`.

Further observation: capsule modules do not import each other. `local_gateway.spl` uses
`Amount`, `AuthorizeRequest`, `PaymentResult` (defined in `gateway_trait.spl`) and
`memory_vault.spl` uses `CardBrand` with no `use` line; the specs re-declare these types
inline. So gateway/vault are not yet coherent as cross-module units.

## Options

| # | Option | Pro | Con |
|---|--------|-----|-----|
| A | Export the `card/` capsule only: `CardBrand` + the five pure validator functions | Pure, panic-free; exactly what the probe consumer needs; no wiring changes | Gateway/vault still private |
| B | Export every non-underscore declaration in all capsules | One step to "everything public" | Publishes gateway/vault modules whose type references are unresolved across modules; freezes connector APIs (Stripe/PayPal/BTCPay) not yet reviewed |
| C | Aggregate `src/mod.spl` with `export use` of all capsules | Single entry point | Same unresolved-import problem as B, plus a new aggregate contract |

## Recommendation: Option A (minimal)

`src/card/card_types.spl`:

```
export CardBrand        # enum CardBrand: Visa, Mastercard, Amex, Discover, JCB, UnionPay, Unknown
```

`src/card/card_validator.spl`:

```
fn luhn_check(card_number: text) -> bool
fn detect_brand(card_number: text) -> CardBrand
fn mask_card_number(card_number: text) -> text
fn validate_expiry(month: int, year: int) -> bool
fn extract_last4(card_number: text) -> text
export luhn_check, detect_brand, mask_card_number, validate_expiry, extract_last4
```

Helpers `_char_to_digit`, `_text_to_int` stay private. No new logic.

## Migration steps

1. (this change) Add the two `export` lines; source-level spec
   `src/lib/nogc_async_mut/payment/test/public_api_spec.spl`.
2. With a working binary: run `card_spec.spl`, `public_api_spec.spl` and the consumer probe
   (expect `payment_consumer: PASS`); only then move status past verification-pending.
   Risk (review finding): `card_validator.spl` has no `use` of `card_types.{CardBrand}`,
   so the card capsule is not fully self-contained; if the probe fails to resolve
   `CardBrand`, add that `use` line as the fix.
3. Gateway/vault: first add real cross-module `use` lines (`gateway_trait` types into
   `local_gateway`, `card_types.CardBrand` into `memory_vault`) and drop the spec-local
   duplicates; then export `Gateway`/`Vault` traits, request/result structs,
   `new_local_gateway`, `new_memory_vault` as a separate owner-reviewed step.
4. HTTP connectors (Stripe/PayPal/BTCPay) and `agent/` stay private until an owner API
   review; optionally add an `src/mod.spl` aggregate (`export use`) last.
5. Update `PROJECT.md` blocker #1 when step 2 passes.
