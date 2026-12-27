# Guide — Universal Installer, Service Lifecycle & Deferred Updater (`install.simple/v1`)

## Overview

The `install.simple/v1` contract unifies installation plans/receipts, native service registration, multi-tenant web deployment snapshots, and deferred next-launch update checks across the Simple ecosystem.

## Modules

- Pure contracts: `std.common.install.{intent_v1, service_contract_v1, web_deploy_contract_v1, update_contract_v1}`
- Runtime providers: `std.nogc_sync_mut.install.{provider_v1, service_provider_v1, web_deploy_v1, update_coordinator_v1}`
- Legacy desktop updater: `std.nogc_sync_mut.desktop.updater` (now enforces SemVer 2.0.0 ordering and rejects unsafe path-only `chmod +x` apply)

## Environment Controls

- `SIMPLE_NO_UPDATE_NOTIFIER=1` (or `true`): suppresses background update checks and interactive stderr notices.

## Honest Qualification Boundaries

- Verified on `linux-aarch64` host: pure-Simple contracts, strict SDN codecs, SHA-256 plan pinning, transaction-rooted local staging/rollback, foreign-unit preservation, native unit rendering, CAS web snapshots, and Launch A/B/C deferred update coordinator.
- Hardware / external-gated: physical firmware flashing, Windows SCM/MSI/WinPE execution, macOS Developer ID / `SMAppService`, FreeBSD VM `rc.d` boot verification, mobile store tracks, and live public `simple_registry` admission.
