# Bidirectional DevHub Remote Client & Server Parity — Scenario Manual

**Status:** `AUTHORED` (manual mirror of [bidirectional_client_server_parity_spec.spl](../../../../test/02_integration/app/dev_server/bidirectional_client_server_parity_spec.spl))
**Source SHA-256:** `cac7c9c0ea62c6b9b9de91f60332017eab7239f0aec2cc15372fe6ccd6c06f60`
**Requirements Covered:** `REQ-SDS-006`, `REQ-SDS-014`
**Plan, Architecture & Design:** [simple_developer_server_carbon_review_replan_2026-12-09.md](../../../03_plan/release/1.0.0/simple_developer_server_carbon_review_replan_2026-12-09.md) · [simple_developer_server_carbon_v1.md](../../../04_architecture/simple_developer_server_carbon_v1.md) · [simple_developer_server_carbon_design_2026-12-09.md](../../../05_design/simple_developer_server_carbon_design_2026-12-09.md)

## Purpose

Documents client-server parity for `DevHubSimpleServerClientV1`, verifying `OperationCatalogV1` resolution (`SDS-C5`), `CAPABILITY_UNSUPPORTED` error alternatives, HTTP/1.1 request framing with identity/CSRF/revision headers, fail-closed HTTP response parsing (`200`, `403`, `409`, `413`, and malformed payloads), and closed-port/unsafe-path client safety.

## Audience

DevHub, CLI, Web Host, and Simple Developer Server maintainers.

## Scope

Covers `src/app/dev_server/devhub_client_v1.spl` composition with `app.dev_server.identity_and_devhub_v1` (`OperationCatalogV1`), `app.dev_server.types_v1`, and `std.nogc_sync_mut.io.tcp.TcpStream`.

## Assumptions and Preconditions

- `canonical_operation_catalog_v1()` remains the single source of truth for typed HTTP method/path bindings across client and server.
- Loopback port `127.0.0.1:1` is closed in the test sandbox so `request_raw` exercises real `TcpStream.connect` failure handling without spawning a daemon.

## Primary Workflow

1. Resolve every canonical `OperationCatalogV1` ID and query an unsupported operation.
2. Format an authenticated `PUT` request and parse `200`, `403`, `409`, `413`, and malformed HTTP responses.
3. Invoke `request_raw` and all Plan section 5 typed operations against `127.0.0.1:1` plus a traversal path.

## Unsupported and Limitations

- Live end-to-end TCP roundtrips against a running `simple_dev_server --serve` daemon are verified separately in the native loopback smoke qualification.

## Scenarios

- **Canonical Operation Catalog & Capability Errors (`REQ-SDS-006`):** Resolves all 9 `OperationCatalogV1` operations (`issue.view`, `issue.create`, `wiki.edit`, `trace.view`, `files.upload`, `chat.send`, `meeting.join`, `delivery.view`, `workload.logs`) and returns `CAPABILITY_UNSUPPORTED:wiki.force_push:alternatives=...` without silently dropping flags.
- **HTTP Request Framing & Fail-Closed Response Parsing (`REQ-SDS-006`, `REQ-SDS-014`):** Emits exact method, path, `Host`, `X-Caller-Principal`, `X-Session-Id`, `X-Csrf-Token`, `X-Expected-Revision`, `Content-Length`, and body; extracts `status`, `content_type`, and `body` for `200`, `403`, `409`, `413`; fails closed on empty, unterminated, invalid-status, malformed-header, and truncated responses.
- **Closed Loopback & Path Traversal Safety (`REQ-SDS-006`, `REQ-SDS-014`):** `request_raw` and all Plan section 5 typed operations (`get_health`, `get_capabilities`, `create_issue`, `get_issue`, `put_wiki`, `get_trace`, `post_room_message`, `join_meeting`, `post_plan`) return `Err(HTTP_CONNECT_FAILED:...)` on `127.0.0.1:1` without panicking, and `..` path segments fail with `INVALID_PATH_SEGMENT`.

## Evidence Captures

```text
exec captures:
- count=9; issue.view..workload.logs resolved; unsup=CAPABILITY_UNSUPPORTED:wiki.force_push:alternatives=issue.view,issue.create,wiki.edit,trace.view,files.upload,chat.send,meeting.join,delivery.view,workload.logs
- PUT /v1/projects/simple/wiki/Guides/Build HTTP/1.1 + Host/X-Caller-Principal/X-Session-Id/X-Csrf-Token/X-Expected-Revision/Content-Length; s200=200; s403=403; s409=409; s413=413; malformed=EMPTY|MISSING_HEADER_TERMINATOR|INVALID_STATUS_CODE|INVALID_HEADER|TRUNCATED_BODY
- 127.0.0.1:1 => HTTP_CONNECT_FAILED across request_raw, get_health, get_capabilities, create_issue, get_issue, put_wiki, get_trace, post_room_message, join_meeting, post_plan; trav=INVALID_PATH_SEGMENT:../secret
```

## Verification and Troubleshooting

- Run `SIMPLE_LIB=src bin/simple test test/02_integration/app/dev_server/bidirectional_client_server_parity_spec.spl --mode=interpreter`.
- Score via `sh scripts/check/sspec-score-seed-lane.shs test/02_integration/app/dev_server/bidirectional_client_server_parity_spec.spl`.

## Generation History

- `2026-12-09`: Authored integration manual (`AUTHORED`).
