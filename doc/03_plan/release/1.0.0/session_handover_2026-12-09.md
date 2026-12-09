# Session handover — Simple 1.0.0 completion

Date: 2026-12-09 (Korea time)
Target: `release/1.0.0`

## Landed this session

- PR #15810 merged at `c00a287b3284fd8087bee1c0a7a7dff5e51752e6`: scoped DevHub project-binding registry and native fixture.
- PR #15831 merged at `102f941c3309977fb9c8b30211c729f68b56320f`: EdDSA JWT owner split. Focused core-c build passed 19/19 modules; fixture passed known-answer, strict/raw verification and refusal controls. Carbon gates passed. Broad baseline compiler/lib/MCP/LSP diagnostics remain as documented; this is not SSOD ingress or release qualification.
- PR #15834 merged at `bd3e4524eda96bf3d5a473f1860ea6dee07ab7f4`: tenth completion evidence checkpoint.
- Simply draft PR #9 is at `46c0c41ea87b3532203b703272d07aa79952e102`. It includes genuine SCV checkpoint preparation and Obsidian failed-qualification receipts, remains draft/unpublished. No public-site launch.
- Previous PR #15496 landed the broad completion plan. The current evidence delta and source receipts are linked there and in #15834.

## Open work and exact state at handover

1. **SSOD ingress:** candidate `d99f93d91d8a` uses the merged dedicated EdDSA signer and fixed-EdDSA JWKS verifier and preserves all 39 fixture guards. Cycle 5 reached 52 modules then failed before link: MIR rejected a `Result<(AuthenticatedSessionV1,T),text>` payload in two call sites. No fixture assertions ran. One cycle remains; a source-backed cycle-6 option is to return a single typed value/private named response from the new helper, preserving preflight, collision checks, store publication and wire behavior. Rebase and get independent review before the last run. Outward session snapshot isolation is separately unqualified.
2. **RBAC issuer:** candidate `5d8713c3af34` has independent source approval for corrected fixture controls. Cycle 5 exposed fixture pointer aliasing; cycle 6 has not run. Treat the issuer only as a trusted internal capability; do not claim mutable-session isolation. Separate authority snapshot candidate `f46dd2ce3585` copies outward session/refresh records and has no native qualification yet.
3. **SCV lease:** generation-fenced owner candidate `637a3af482bf`, Astra-reviewed; native fixture not run.
4. **Wiki A4:** Git generation registry candidate `b3c4b965b630`, Astra-reviewed; native fixture not run. It observes a read-only immutable Git generation; page reading/publication CAS remains open.
5. **Simply:** PR #9 remains draft at the pin above. Catalog has 21 projects and 158 tool routes (179 total items including indexes). Current counts in the tenth checkpoint: 2 project and 8 tool captures, 169 items without product/tool capture; visual baselines cover 400 images. Obsidian lookup failed at parse/HIR on the documented pins; no usable install or capture.
6. **Full plan:** A1–A11, S1–S5, C1–C7, P1–P5 and milestones M0–M5 are not all complete. The first demo, installed candidate conformance, live authorized SCV worker, team mail/messenger, hosted orchestration, whole-edition specification/export coverage, runtime C retirement and final release qualification remain open per the completion plan/evidence delta.

## Resume procedure

- Start by fetching `origin/release/1.0.0`; it was `dd2cccdd74bbbb979b264ac08cecc083799b4dac` when this handover was prepared. Rebase only clean, session-owned branches. Main worktree has unrelated dirty `.spipe/spipe` and `doc/08_tracking/test/test_db.xxh3_4b4dcc83834e0f22.csm`; preserve both.
- Check current job/resource state before any native build. Earlier disk guard stopped an RBAC build after >256 MiB root-space decline. Keep private caches and receipts; do not clean other sessions' data.
- Respect existing six-cycle caps: SSOD is at cycle 5; RBAC at cycle 5. A6 mail, A7 mail and A10 queue lanes reached their prior caps. Do not rerun unchanged failures.
- For each landed change, use the protected-branch PR workflow: push only the owned branch, compare `gh pr diff` byte-for-byte with the local base diff, read comments/checks, record independent review, then merge with `--admin --merge --match-head-commit` only when no failing change-attributable gate exists. Never push directly to `release/1.0.0`.
- Keep claims scoped to exact source, compiler, profile and fixture. A source review or baseline-diagnostic comparison is not a PASS for an unexecuted feature or full release.

## Source records

- [Completion plan](simple_completion_plan_2026-12-08.md)
- [Evidence ledger](simple_completion_evidence_ledger_2026-12-09.md)
- [Tenth evidence delta](simple_completion_evidence_delta_2026-12-09.md)
- [EdDSA owner evidence](../../../../05_design/infra/security/ssod_eddsa_owner_isolation_v1.md)
- [Obsidian qualification receipt](obsidian_lookup_blocked_2026-12-09.md)
