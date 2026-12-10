# DevHub Authenticated Issue-Evidence Read Ingress Specification

- **Section ID:** `devhub-issue-evidence-ingress`
- **Source Owner:** [`issue_evidence_ingress_v1.spl`](../../../../src/app/devhub/issue_evidence_ingress_v1.spl)
- **Executable SSpec:** [`issue_evidence_ingress_spec.spl`](../../../../test/02_integration/app/devhub/issue_evidence_ingress_spec.spl)
- **Native Fixture:** [`main.spl`](../../../../test/fixtures/devhub/issue_evidence_ingress/main.spl)

## Purpose and Audience

Verifies the trusted DevHub read-ingress composition across SSOD EdDSA bearer-token verification (`SsodServerV1.verify_access_session`), host-supplied service audience and millisecond clock checks, operator project binding resolution (`DevHubProjectBindingResolverV1`), RBAC read-permit issuance (`DevHubProjectPermitIssuerV1`), cross-owner wiki/trace pin checks, and bounded Caret issue-evidence rendering (`devhub_issue_evidence_read_v1`) for linked-only `not_run` SSpec evidence.

| Requirement | Scenario | Expected Verification |
|---|---|---|
| `REQ-A3-A4-A5-A8-INGRESS-001` | Valid SSOD EdDSA token & bound selector (`sel-left` for `alice`, `sel-right` for `bob`) | Verifies EdDSA signature, host-supplied audience, live session & millisecond expiry, issues immediate `Buffered` `Read` permit, checks matching `wiki_owner_id` & `repository_id`, and returns `not_run` linked evidence HTML without trusting caller-supplied scope, audience, clock, or permit values. |
| `REQ-A3-A4-A5-A8-INGRESS-001` | Wrong audience, tampered token, sub-second expiry, unbound selector, unauthorized project | Fails closed (`issue_ingress_unauthenticated` for auth/audience/sub-second expiry; non-disclosing `issue_ingress_unavailable` for unbound selector or RBAC denial) with zero issue/wiki/pin/trace lookup invocations. |
| `REQ-A3-A4-A5-A8-INGRESS-001` | Cross-owner wiki/pin mismatch, stale issue revision, revocation, policy bump | Rejects rogue wiki owner (`wiki_document_unavailable`) before pin lookup, rogue pin repository (`issue_evidence_unavailable`) before trace lookup, stale revision (`issue_revision_conflict`), and revoked sessions or stale policy revisions (`issue_ingress_unauthenticated`). |
