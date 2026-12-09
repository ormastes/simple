# Managed Service Server & Textual Journal/Index — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [managed_service_and_journal_spec.spl](../../../../test/01_unit/app/dev_server/managed_service_and_journal_spec.spl))
**Source SHA-256:** `d2cacfe3348e2de0de92b2da3e44062f19a25319b6ded64c1d597f52bb3eca83`
**Requirements Covered:** `REQ-SDS-002`, `REQ-SDS-004`, `REQ-SDS-005`
**Plan, Architecture & Design:** [simple_developer_server_carbon_review_replan_2026-12-09.md](../../../03_plan/release/1.0.0/simple_developer_server_carbon_review_replan_2026-12-09.md) · [simple_developer_server_carbon_v1.md](../../../04_architecture/simple_developer_server_carbon_v1.md) · [simple_developer_server_carbon_design_2026-12-09.md](../../../05_design/simple_developer_server_carbon_design_2026-12-09.md)

## Purpose

Documents `ManagedServiceHostV1` packaging shapes, staged generation upgrade/rollback/non-destructive uninstall, uniform 6-stage local/remote interceptors, single-owner transaction isolation, partition/singleton fencing, and `project_services_v1` checksummed append-journal recovery + ACL-first keyset index pagination.

## Audience

Managed service runtime, storage journal, and package lifecycle engineers.

## Scope

Covers `.swa`/`.spk` package shapes, dependency checks, rollback, data retention on uninstall, `auth_admission -> concurrency_budget -> transaction_boundary -> domain_handler -> commit_and_outbox -> audit_and_result` parity, `TX_CROSS_OWNER_FORBIDDEN`, `STALE_OWNER_GENERATION`, `SINGLETON_LEASE_EXPIRED`, torn-tail replay, and ACL-filtered cursor pagination.

## Assumptions and Preconditions

- Regular `.spk` archives carry service/CLI/composition descriptors without introducing new archive extensions.

## Primary Workflow

1. Install web, service, CLI, and composition packages; upgrade, rollback, and uninstall preserving persistent data.
2. Invoke stateless, partition, and singleton components across local and HTTP transports and trigger boundary rejections.
3. Replay checksummed append frames with duplicates and a torn tail, then paginate an ACL-filtered snapshot index.

## Unsupported and Limitations

- Exercises single-process host state; multi-host deployment orchestration and live HTTP listeners are tested in integration and system suites.

## Scenarios

- **Four Package Shapes & Non-Destructive Uninstall (`REQ-SDS-004`):** Verifies all 4 shapes install, `tracker-svc` upgrades to generation 2, rolls back to generation 1, and uninstalls while keeping `var/tracker`.
- **Uniform Interceptors & Fencing (`REQ-SDS-005`):** Confirms identical 6-stage interceptor list across local/HTTP calls, and enforces `TX_CROSS_OWNER_FORBIDDEN`, `STALE_OWNER_GENERATION`, and `SINGLETON_LEASE_EXPIRED`.
- **Torn-Tail Recovery & ACL-First Keyset Index (`REQ-SDS-002`):** Deduplicates repeated `mutation_id`, truncates corrupt uncommitted tail, excludes unauthorized docs before total calculation, and rejects `gen4:1` stale cursors.

## Evidence Captures

```text
exec captures:
- shapes=true,true,true,true;upg=2;rb=1;kept=var/tracker
- stages_match=true;local_rev=1;remote_rev=2;cross=TX_CROSS_OWNER_FORBIDDEN;part_ok=true;stale=STALE_OWNER_GENERATION;sing=SINGLETON_LEASE_EXPIRED
- committed=2;dedup=1;torn=1;rev=2;saved=2;disk_c=2;disk_torn=1;disk_rev=2;deleted=true;alice_total=2;p2_id=d3;stale=INDEX_CURSOR_REVISION_INCOMPATIBLE
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/01_unit/app/dev_server/managed_service_and_journal_spec.spl`.

## Generation History

- `2026-12-09`: Authored unit manual (`AUTHORED`).
