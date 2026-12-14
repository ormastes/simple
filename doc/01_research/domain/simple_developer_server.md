# Domain Research — Simple Developer Server

**Date:** 2026-12-09

## 1. Managed Service Container Model (Jakarta Enterprise Beans 4.0 Analogy)

Enterprise component containers separate business handlers from cross-cutting concerns (transport authentication, concurrency pooling, transaction boundaries, timer scheduling, and durable message consumption) using a uniform invocation envelope and deterministic interceptor pipeline. In Simple's developer server:
- **6 Component Scopes:** Stateless request pools, partition/session serialized actors, process/tenant/cluster scoped singletons (with renewable fencing leases), durable queue message-driven handlers, coalescing occurrence-id timers, and supervised external process endpoints.
- **4 Transaction Modes:** `JoinOrStart`, `RequireExisting`, `Independent`, `NoTransaction`, rejecting cross-owner transaction propagation and pushing external provider calls strictly after commit+outbox durability.

## 2. Identity, OIDC Federation & BFF Pattern

IETF OAuth 2.0 for Browser-Based Applications (BFF pattern) keeps refresh/access tokens server-side behind same-origin opaque session cookies with CSRF protection, S256 PKCE, and callback state/nonce checks. Enterprise federation (Microsoft Entra ID, Google Workspace, GitHub/GitHub Apps, GitLab, Slack, Atlassian 3LO, generic OIDC/SAML) requires:
- Rejecting silent account linking based on email address alone; requiring explicit reauthentication.
- Separating user sign-in identities from installation/bot/app connector grants.
- Failing closed when deterministic fixture keys are configured in hosted profiles.

## 3. Resumable Object Transfer, Partitioned Messaging & Single-Room SFU Conferencing

- **Storage Multipart Lifecycle:** Quota reservation -> upload session -> staged part verification -> final byte-count & SHA-256 verification -> atomic namespace revision publish -> garbage collection of expired staging and retention protection against active traceability/evidence references.
- **High-Scale Messenger (`1.2M` concurrent users):** Per-room fenced ordering writer + gateway-group fan-out tree (sending one copy per subscribed gateway group) + gap-reporting per-device resume cursors + slow-client disconnect without blocking healthy peers. Capacity formula: `ceil(1,200,000 / (C * U)) + F` measured per-node sockets.
- **Single-Room WebRTC SFU (`1,000` participants):** RFC 7667 / RFC 8853 / RFC 8656 ICE/STUN/TURN + DTLS-SRTP SFU with simulcast layer selection (bounded receiver layout, e.g., 1 stage + 9 thumbnails ~ `2.35 Mb/s` per subscriber), cascading downstream layer deduplication, moderator media-node revocation across reconnect, and strict separation of interactive (1,000 publishers), webinar (8+992), and broadcast replay profiles.
