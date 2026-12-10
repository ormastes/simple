# A3: hosted issue-evidence read ingress — owner composition blocker

**Status:** source review at `c0fec8f1643`; hosted read not implemented.
Do not attach an evidence route to an unverified transport. This document
records the outstanding composition required by the existing
[issue-evidence read contract](issue_evidence_read_v1.md).

## Observed owner boundaries

| Owner at baseline | Available capability | Missing composition for hosted read |
|---|---|---|
| `src/app/devhub/gui_server.spl:60–80,106–131` | Loopback HTTP GUI. Request parser processes GET path, consumes headers, closes connection, serves static HTML and /api/status. | No established authenticated request context, TLS endpoint, or typed issue-evidence dispatch. Keep this local status surface separate. |
| `src/app/devhub/cmd_api.spl:1–60`, `main.spl:83–84` | Outbound REST client for external configured Atlassian providers. | Not an inbound semantic API or a DevHub authority/session owner. |
| `src/app/ssod/main.spl:1–48,68–100` | CLI status/discovery/JWKS and TCP HTTP service; the default builder uses deterministic fixture-style seeds and its HTTP parsing returns method, path and body. | No provisioned hosted transport binding from this process to DevHub. Production deployment requires authority-owned key configuration and authenticated transport. |
| `src/lib/nogc_sync_mut/security/ssod/ssod_server_v1.spl:153–299`, `authority_store_v1.spl:125–173` | SSOD issuance, WebAuthn session creation, session lifecycle and revocation. | The DevHub consumer still needs the verified, current session over an authority-owned transport boundary. OIDC/JWT component availability does not establish the consumer. |
| `src/lib/nogc_sync_mut/security/enforcement/gate.spl:59–110` | CapabilityGate issues a permit from a security context, roles, required capability, operation, resource, generation, revision, validity window and audit obligation. | No production DevHub call to this owner at the pin. The trusted policy owner must select roles and capabilities for the independently resolved canonical project; the ingress cannot assign them from request data. |
| `src/app/devhub/project_authority_v1.spl:45–95` | Checks current authority store session, scope/revision, operation-specific permit and audit obligation at immediate admission. | Explicitly assumes transport verification and the permit issuer happened outside this function. A typed struct supplied to it is not proof of either. |
| `src/app/devhub/issue_evidence_read_v1.spl:23–50,137–161` | Composes the issue snapshot, scoped wiki, independently resolved trace pin and retained trace binding, then invokes Caret's checked renderer. | The project, issue, wiki, pin and trace lookups must come from trusted owning services, not request fields or fixture callbacks. No production caller of this composition was found in the searched `src/app` tree. |

The local native issue-evidence fixture already executes the domain read and
renders its synthetic, linked-only evidence; it does not resolve these
ingress or deployment obligations. Its `not_run` outcome must remain so.

## Required owner integration

1. **Transport/session owner:** supply one authenticated request boundary for
   browser and semantic/CLI clients, bound to the admitted TLS service identity
   or approved local authenticated channel. Validate the configured issuer,
   recipient/client, token type, temporal validity, cryptographic verification
   and current authority-store session/principal/realm/generation; bind the
   resulting context to the request lifetime. Do not accept serialized
   AuthenticatedSessionV1 from an external caller. The authority owner, not
   DevHub GUI or raw REST client, owns these decisions and key rotation.
2. **Project/policy owner:** resolve a user-requested project selector to its
   canonical realm/project and current policy revision using the admitted
   project binding. Derive effective roles, exact read capability and project
   resource from the verified context and policy. Request an immediate read
   permit from CapabilityGate, bounded by the current session validity.
   Do not accept a serialized permit, policy revision, resource or roles as
   authority. The gate and DevHub project admission run consistently with the
   current store; no deferred authority or unverified cached principal.
3. **Data/trace owners:** independently resolve the exact issue generation and
   selected project/wiki/trace pins. A caller may state an expected revision
   or issue selector, not assert that it is the trusted generation. Inject
   production owner lookups into the existing typed read and render only its
   authorized result. Authorize before materializing content or populating
   request-visible caches. Preserve snapshot identity across both clients.
4. **Hosted DevHub composition:** expose the same authorized typed operation
   through both clients on the trusted ingress. Keep direct read contracts
   unchanged. Errors must not reveal another project's record existence;
   attribution records the actual principal/session/project and outcome.
   Limit body size, request concurrency, cancellation and response lifetime
   in the host owner. Operate with revocation and restart behavior rather
   than indefinitely retaining authenticated context.

These are owner-interface acceptance requirements; the source review did not
identify a ready production ingress to wire without first implementing them.

## Acceptance against actual hosted producer

| Scenario | Required observation |
|---|---|
| Two projects and two users, scoped grants | Browser and semantic client use actual independently verified sessions; both return the same canonical issue + wiki revision + trace snapshot and exact evidence for the permitted project. |
| Denied or unavailable project | Non-disclosing denial, no issue/wiki/trace lookup or renderer work for the rejected request; no cached result. |
| Revision and generation drift | A stale expected revision reports a conflict or unavailable according to the owning contract; current pinned data is not silently substituted. |
| Session revocation, expiry, policy change, restart | A stale binding cannot authorize another read; owner reloads valid authority or requires authentication under policy. |
| Invalid client binding and malformed request | Fail closed at the transport/authority owner; no raw caller-supplied session, permit, scope or trusted pin is admitted. |
| Identical linked-only versus executed evidence | Both surfaces show not-run for a synthetic linked-only graph; only a current real TestDB/trace-owned observation can show execution or pass. |

Record hosted service and client builds, authority/policy revision, project,
session and snapshot identities, request/response observations, known
negative controls, actual producer and timestamps. Do not publish an
unqualified hosted endpoint or label a private callback fixture a cross-client
transport test. No new implementation or native execution is claimed here.

## Qualified in-process authenticated ingress slice

- Tested commit: `06204829cc13a5c3fd6bff75cb4f180cc7f71832` (`work/release/completion-a3-a4-a5-a8-issue-evidence-ingress-20261209`, merged via reviewed PR on `release/1.0.0`).
- Producer: `/home/yoon/dev/simple-completion-m0-build-attempt6/stage3/x86_64-unknown-linux-gnu/stage2-admitted/simple` (SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`).
- Qualification run (`cycle1`):
  - Native build (`test/fixtures/devhub/issue_evidence_ingress/main.spl`, `core-c-bootstrap`, `--entry-closure --strip`): `BUILD_EXIT=0` (`873s`), `build.log` SHA-256 `fdc46e71ca8a1d23c8d4e12d2f2bbbaf00e156623f6eab53c65e62ecbb1db52d`, probe SHA-256 `5f1e1b53632f2850763adf7a078de3e36fe9c4e55e402fcb6452b9e3c73c209e`.
  - Executed native probe: `RUN_EXIT=0`, `PEAK_RSS_KIB=149916`, `run.log` SHA-256 `775eb55ea9090a611f04ec367aaf236ea6d9d34a67ab7e27e14e8e27c4f568f8` (3 `PASS` lines: authenticated ingress happy path, `Read`/`Write` capability & project scope denials, and `session_revoked`/`token_expired` negative controls).
  - Receipt logs directory: `/home/yoon/dev/simple-completion-w2a-ingress-native-20261209/cycle1`.
- Truthful scope: This qualifies the in-process authenticated issue-evidence read ingress (`src/app/devhub/issue_evidence_ingress_v1.spl`), its semantic permit-scope/principal checks (`src/app/devhub/project_permit_issuer_v1.spl`), its standalone fixture, and SPipe spec/manual (`test/02_integration/app/devhub/issue_evidence_ingress_spec.spl`, `doc/06_spec/02_integration/app/devhub/issue_evidence_ingress_spec.md`). Hosted HTTP/TLS endpoint wiring, request body/concurrency limits, and denial audit sink attribution remain open.
