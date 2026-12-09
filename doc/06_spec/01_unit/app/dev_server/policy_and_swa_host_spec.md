# Policy & Hosted SWA Archive/Router — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [policy_and_swa_host_spec.spl](../../../../test/01_unit/app/dev_server/policy_and_swa_host_spec.spl))
**Source SHA-256:** `854bf15a03bd4d158faf94e6684a034e56e7aa2c59e5f540ba34fa83dd207ad4`
**Requirements Covered:** `REQ-SDS-003`
**Plan, Architecture & Design:** [simple_developer_server_carbon_review_replan_2026-12-09.md](../../../03_plan/release/1.0.0/simple_developer_server_carbon_review_replan_2026-12-09.md) · [simple_developer_server_carbon_v1.md](../../../04_architecture/simple_developer_server_carbon_v1.md) · [simple_developer_server_carbon_design_2026-12-09.md](../../../05_design/simple_developer_server_carbon_design_2026-12-09.md)

## Purpose

Documents fail-closed validation of [developer_server_policy_v1.sdn](../../../../config/dev_server/developer_server_policy_v1.sdn), canonical `META-SWA/descriptor.sdn` vs legacy `META-SWA/webapp.sdn` SWA archive handling, and HTTP/SSE/WS security enforcement in `HostedSwaRouterV1`.

## Audience

Packaging, web host, and platform security engineers.

## Scope

Covers policy schema/bound checks, duplicate/hosted-seed refusal, canonical SWA ZIP assembly/inspection, conflicting duplicate descriptor rejection, `META-SWA/` HTTP denial, path traversal, CSRF, body limits, SSE formatting, and WebSocket origin validation.

## Assumptions and Preconditions

- [developer_server_policy_v1.sdn](../../../../config/dev_server/developer_server_policy_v1.sdn) exists with `schema: "simple.developer-server-policy/v1"`.

## Primary Workflow

1. Validate canonical policy SDN and test malformed/hosted-seed negative controls.
2. Build and inspect canonical `META-SWA/descriptor.sdn`, legacy-only `META-SWA/webapp.sdn`, and conflicting dual archives.
3. Mount SWA bytes in `HostedSwaRouterV1` and exercise valid and adversarial HTTP/SSE/WS requests.

## Unsupported and Limitations

- Uses in-memory SWA ZIP byte payloads rather than reading deployed disk packages; deployed loopback TCP routing is covered separately by `simple_dev_server --serve`.

## Scenarios

- **Policy Validation (`REQ-SDS-003`):** Confirms `ok=true`, `profiles=4`, `owners=13`, and rejects duplicate scalar keys or hosted profiles enabling fixture seeds.
- **SWA Descriptor Precedence (`REQ-SDS-003`):** Emits `META-SWA/descriptor.sdn`, falls back to legacy `webapp.sdn` only when absent, and returns `SWA_CONFLICTING_DESCRIPTOR` on differing duplicates.
- **Hosted SWA Router & Streams (`REQ-SDS-003`):** Returns `200` for mounted assets/controllers, `403 SWA_META_NOT_PUBLIC` on `META-SWA/*`, `403` on traversal/CSRF mismatch, `413` over body limit, valid SSE frame, and `WS_ORIGIN_MISMATCH`.

## Evidence Captures

```text
exec captures:
- ok=true;schema=simple.developer-server-policy/v1;profiles=4;owners=13;dup_ok=false;seed_ok=false
- canon=canonical_descriptor_sdn;legacy=legacy_webapp_sdn;conflict=SWA_CONFLICTING_DESCRIPTOR
- asset=200;ctrl=200|gen=7;meta=403:SWA_META_NOT_PUBLIC;trav=403;csrf=403;body=413;sse_has=true;ws=WS_ORIGIN_MISMATCH
```

## Verification and Troubleshooting

- Run `sh scripts/check/sspec-score-seed-lane.shs test/01_unit/app/dev_server/policy_and_swa_host_spec.spl`.

## Generation History

- `2026-12-09`: Authored unit manual (`AUTHORED`).
