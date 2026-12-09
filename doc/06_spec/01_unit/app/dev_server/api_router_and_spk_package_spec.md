# SPK Service Package & DevServer REST API Router — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [api_router_and_spk_package_spec.spl](../../../../test/01_unit/app/dev_server/api_router_and_spk_package_spec.spl))
**Source SHA-256:** `1e5ff74cf6d7bb3e130585339ab10207eeb9fb8a39f410f743d5e60f8f59b61e`
**Requirements Covered:** `REQ-SDS-004`, `REQ-SDS-005`, `REQ-SDS-006`, `REQ-SDS-008`, `REQ-SDS-009`, `REQ-SDS-010`, `REQ-SDS-011`, `REQ-SDS-013`
**Plan, Architecture & Design:** [simple_developer_server_carbon_review_replan_2026-12-09.md](../../../03_plan/release/1.0.0/simple_developer_server_carbon_review_replan_2026-12-09.md) · [simple_developer_server_carbon_v1.md](../../../04_architecture/simple_developer_server_carbon_v1.md) · [simple_developer_server_carbon_design_2026-12-09.md](../../../05_design/simple_developer_server_carbon_design_2026-12-09.md)

## Purpose

Documents regular `.spk` archive construction, inspection, and `ServiceManifestV1` conversion in [spk_service_package_v1.spl](../../../../src/app/dev_server/spk_service_package_v1.spl) alongside REST/SSE HTTP dispatch through `ManagedServiceHostV1` admission in [api_router_v1.spl](../../../../src/app/dev_server/api_router_v1.spl).

## Audience

Packaging, API gateway, and managed service runtime engineers.

## Scope

Covers `ServiceSpk` (`META-SPK/service_manifest.sdn`), `CliSpk` (`META-SPK/cli_manifest.sdn`), and `CompositionSpk` (`META-SPK/composition.sdn`) archives, `WebSwa` rejection, missing/conflicting/traversal `.spk` rejections, canonical 64-hex SHA-256 digests, `/health` SDN, `/v1/capabilities` JSON, `ManagedServiceHostV1` caller admission (`CALLER_NOT_PERMITTED`), and all 9 `OperationCatalogV1` routes plus `/v1/projects/{p}/plans`.

## Assumptions and Preconditions

- [developer_server_policy_v1.sdn](../../../../config/dev_server/developer_server_policy_v1.sdn) defines the 3 `.spk` descriptor paths under `package_shapes`.
- `DevServerApiRouterV1.new_seeded_local_v1()` initializes `ManagedServiceHostV1` with `permitted_callers: ["alice", "devhub-bot"]`.

## Primary Workflow

1. Build and inspect `service`, `cli`, and `composition` `.spk` archives, convert to `ServiceManifestV1`, and install in `ManagedServiceHostV1`.
2. Verify fail-closed rejections for `WebSwa`, missing `META-SPK/*.sdn`, conflicting shape descriptors, and `..` / `\` / `%2e` traversal entries.
3. Dispatch `/health`, `/v1/capabilities`, unauthorized/authorized Tracker and Wiki routes, Caret trace, file uploads, room messaging, meeting joins, SCV deliveries, orchestrator plans, and SSE event streams.

## Unsupported and Limitations

- Uses in-memory `.spk` ZIP byte arrays and `DevServerApiRouterV1.handle_http` structs rather than disk I/O or OS loopback sockets.

## Scenarios

- **SPK Shapes & Manifest Conversion (`REQ-SDS-004`):** Verifies the 3 `.spk` descriptor paths, rejects `WebSwa` (`SPK_SHAPE_MUST_NOT_BE_WEB_SWA`), checks deterministic 64-hex SHA-256, and installs converted manifests.
- **SPK Fail-Closed Guards (`REQ-SDS-004`):** Returns `SPK_DESCRIPTOR_MISSING`, `SPK_CONFLICTING_DESCRIPTORS`, and `SPK_PATH_TRAVERSAL` for `..`, `\`, and `%2e`.
- **Health, Capabilities, Admission, Tracker & Wiki (`REQ-SDS-005`, `REQ-SDS-006`, `REQ-SDS-008`):** Returns `200` SDN `/health`, `200` JSON `/v1/capabilities` (query stripped), `403 CALLER_NOT_PERMITTED` for empty/unpermitted callers, `200`/`404 ISSUE_NOT_FOUND` for Tracker issues (with single-pass `\\n`/`\t` JSON round-trip), and `200`/nested `/wiki/Guides/Build`/`403 WIKI_ACCESS_DENIED`/`409 WIKI_BASE_REVISION_CONFLICT` for Wiki edits.
- **Trace, Files, Chat, Meetings, SCV, Plans & SSE (`REQ-SDS-008`..`REQ-SDS-011`, `REQ-SDS-013`):** Returns `aggregateState` (`incomplete_planned`), `uploadId`, chat `seq` vs `403 MEMBERSHIP_REVOKED`, meeting `grant`, SCV delivery lookup, `planId` + `planSha256`, and `200 text/event-stream` SSE events.

## Evidence Captures

```text
exec captures:
- paths=META-SPK/service_manifest.sdn|META-SPK/cli_manifest.sdn|META-SPK/composition.sdn;web=SPK_SHAPE_MUST_NOT_BE_WEB_SWA;sha_len=64;sha_eq=true;ext=spk
- miss=SPK_DESCRIPTOR_MISSING;conf=SPK_CONFLICTING_DESCRIPTORS;dotdot=SPK_PATH_TRAVERSAL;bs=SPK_PATH_TRAVERSAL;pct=SPK_PATH_TRAVERSAL
- health=200:true;caps=200:true;empty=403:CALLER_NOT_PERMITTED;mallory=403:CALLER_NOT_PERMITTED;iss_404=404:ISSUE_NOT_FOUND;wiki_stale=409:WIKI_BASE_REVISION_CONFLICT;wiki_nested=200:true:200:true;wiki_acl=403:WIKI_ACCESS_DENIED;esc_rt=200:true
- trace=200:true;upload=200:true;chat_ok=200:true;chat_rev=403:MEMBERSHIP_REVOKED;mtg=200:true;deliv=200:true;plan=200:true;sse=200:true:true
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/01_unit/app/dev_server/api_router_and_spk_package_spec.spl`.

## Generation History

- `2026-12-09`: Authored unit manual (`AUTHORED`).
