# FreeBSD offline command-owner fixture lacks current publication authority

- Date: 2026-12-07
- Severity: P2
- Status: OPEN

Current release qualification run 47740858572 at c423b3c7aa21e23c8d9cf94a6a4885325461dcb5 failed before guest qualification: bootstrap_phase_command_owner_test.shs did not include the real publication checker in its isolated source fixture.

A local candidate on 51d371d179e1a59d66a2fa894236e2204c7700e2 copied the canonical checker and dependency closure, then ran the actual fixture. The checker was invoked and correctly refused the fixture's uncommitted/invalid admission. No guard was weakened or replaced. The candidate is retained privately as investigation evidence, not a passing fix.

Owner action: reconcile the fixture with the current canonical publication authority using the approved test-fixture owner and authenticated/admitted evidence. Preserve real positive and negative authority checks. Do not bypass the checker. Re-execute the offline contract before actual FreeBSD guest bootstrap qualification.

Evidence: workflow https://github.com/ormastes/simple/actions/runs/47740858572 ; local fixture exit 1 after dependency copy. TODO 961 remains blocked. No guest or native CLI pass.
