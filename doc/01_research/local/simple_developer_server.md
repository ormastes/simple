# Local Research — Simple Developer Server

**Date:** 2026-12-09
**Baseline:** `release/1.0.0` (`065804c17d0`)

## 1. Audited In-Tree Owners

1. **DevHub & Project Authority (`src/app/devhub/`):**
   - `project_authority_v1.spl` implements `devhub_project_authorize_v1`, enforcing length-framed `devhub.project.v1:{len}:{realm}:{len}:{project_id}` resources, realm-scoped session validation, `ExecutionPermitV1` exact resource match (no wildcards), and `DurableIntentBeforeEffect` for mutating operations.
   - `operations_checkpoint_v1.spl` implements `devhub_checkpoint_encode_v1` / `devhub_checkpoint_verify_v1` over canonical `ustar` with `devhub-checkpoint/1` metadata for 8 owners (`devhub`, `wiki`, `tracker`, `messenger`, `mail`, `trace`, `scv`, `orchestrator`).
   - `gui_server.spl` binds `TcpListener` on `127.0.0.1` and serves loopback status/dashboard routes.
   - `wiki_scope_authority_v1.spl`, `wiki_document_read_v1.spl`, `cmd_messenger.spl`, `adapter_minio.spl`, and `gh_compat.spl` provide existing scope, messenger, storage, and GitHub CLI compatibility boundaries.

2. **Identity (`src/app/ssod/main.spl`, `src/lib/nogc_sync_mut/security/`):**
   - `ssod/main.spl` runs `SsodServerV1` with discovery, JWKS, and HTTP request handling, but currently populates keys via `_deterministic_seed(11u8..44u8)` suitable only for local dev fixtures.
   - `src/lib/nogc_sync_mut/security/web/bff_v1.spl` implements same-origin BFF callback state/nonce, S256 PKCE, CSRF, and WebSocket origin checks.

3. **Web Host, SWA & Packaging (`src/compiler/70.backend/linker/swa_zip*.spl`, `src/app/simple_web_server/`, `src/app/pkg/`):**
   - `swa_zip.spl` and `swa_zip_reader.spl` read/write `META-SWA/descriptor.sdn`, `META-SWA/manifest.sdn`, `modules/*.smf`, `public/*`, and `i18n/messages*.sdn`, while `doc/06_spec/01_unit/app/web_packaging/advanced_packaging_spec.md` expects `META-SWA/webapp.sdn`.
   - `src/lib/nogc_sync_mut/archive/zip.spl` provides pure-Simple `ZipFile`, `zip_write`, `zip_write_stored`, `zip_entries`, and `zip_extract` requiring no external C zip dependency.
   - `src/app/pkg/lock_codec.spl` provides canonical `package.lock.sdn` v2 serialization.

4. **SCV Queue, Orchestrator, Tracker, Traceability, Mail, Messenger & Daemon SDK:**
   - `src/app/scv/gateway_publish_queue_v1.spl` defines `ScvGatewayPublishQueueV1` (`QUEUE_CAPACITY_V1 = 64`, `QUEUE_ATTEMPTS_V1 = 16`) with fencing, lease expiry -> `reconcile`, and `published`/`conflict`/`base_conflict` outcomes.
   - `src/app/orchestrator/server_command_v1.spl` implements server selection and controller gateway request dispatch.
   - `src/app/mail_server/delivery_state_v1.spl` implements `MailDeliveryRecordV1` (`Pending -> Leased -> Submitting -> RemoteAccepted|Retry|PermanentFailure|Uncertain`).
   - `src/app/llm_caret/messaging/adapter/server/api.spl` defines `/v1/rooms/{id}/messages`, `/v1/rooms/{id}/cursor`, `/v1/rooms/{id}/events`, and `/v1/rooms/{id}/members/{member}` with idempotency keys and scopes.
   - `src/lib/nogc_sync_mut/daemon_sdk/` and `src/lib/nogc_sync_mut/service/` provide PID lock, lease, audit log, and framed IPC primitives; `src/app/daemon/main.spl` provides `simple daemon list|use`.

## 2. Closure & Policy Constraints

- `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl` enforces `CLI_MAIN_CLOSURE_CEILING = 1669` on `src/app/cli/main.spl`; adding `src/app/dev_server/` as a standalone tool avoids growing the root CLI closure.
- `config/tools/compute_policy_tools.sdn` and `config/tools/error_report_tools.sdn` must stay in lockstep across all shipped tools (currently 25 -> 26 with `simple_dev_server`).
