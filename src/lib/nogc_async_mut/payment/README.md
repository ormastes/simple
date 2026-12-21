# simple-payment

# simple-payment

> [!NOTE]
> **This directory moved to [ormastes/simple-payment](https://github.com/ormastes/simple-payment).** It is a frozen Phase 1 transition snapshot kept so `ormastes/simple` keeps building; make changes in the destination repository.

| | |
|---|---|
| Repository | [simple-payment/src](https://github.com/ormastes/simple-payment/tree/main/src) |
| Build & install | [destination README](https://github.com/ormastes/simple-payment/blob/main/README.md) (usage and external consumer) |
| Issues & tracking | [destination SDN trackers](https://github.com/ormastes/simple-payment/blob/main/doc/08_tracking/README.md) |
| Snapshot | [`3b2f68390a7`](https://github.com/ormastes/simple/tree/3b2f68390a7fe343dfd8b7dcce7f36a4a206ac4a/src/lib/nogc_async_mut/payment) (3b2f68390a7fe343dfd8b7dcce7f36a4a206ac4a), taken from `release/1.0.0` |
| Destination baseline | [`7f940336ff8`](https://github.com/ormastes/simple-payment/commit/7f940336ff89058b9eb324b6380150c294c9f294) (7f940336ff89058b9eb324b6380150c294c9f294), PR #1 |
| Handoff & removal gates | [repo_split_cohort1_handoff_2026-12-16.sdn](../../../../doc/03_plan/infra/ecosystem_presentation/repo_split_cohort1_handoff_2026-12-16.sdn) |

*CI freeze enforcement:* Unauthorized edits to this legacy tree are blocked by `scripts/check/check-frozen-migrated-sources.shs` (`config/check/frozen_migrated_sources.sdn`).

Credit and payment access interface library for Simple Language.

MDSOC+ architecture. SFM Trusted module. Pure Simple implementation.

## Features

- **Gateway abstraction** — `authorize/capture/charge/refund/void/tokenize` across payment processors
- **Tokenized vault** — PCI-aware card storage (never stores raw PAN/CVV)
- **Card validation** — Luhn check, BIN detection, expiry validation
- **HW terminal adapter** — CardReader trait for EMV/NFC/mag-stripe readers
- **LLM agent tool** — token-only payment interface (agent never sees raw card data)
- **CLI payment** — terminal-based payment operations

## Status

**M1: Interface skeleton** — traits, types, failing specs, TODOs.

## Usage

```bash
# Run tests (all currently failing — skeleton only)
bin/simple test test/gateway_spec.spl
bin/simple test test/vault_spec.spl
bin/simple test test/card_spec.spl
bin/simple test test/agent_spec.spl
bin/simple test test/sfm_spec.spl
```

## Architecture

See `doc/04_architecture/payment/mdsoc_payment_arch.md`.

## License

Apache-2.0
