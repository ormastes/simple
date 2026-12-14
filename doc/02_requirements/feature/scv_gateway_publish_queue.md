# SCV gateway durable publish queue v1

Selected contract: completion plan A10 / §4 (2026-12-08). This slice is the
local durable queue; remote operations remain in the existing topic owner.

- REQ-SCV-GHQ-001: durable admission references an exact prepared outbox
  identity under the granted repository/principal scope; repeats preserve
  logical identity, conflicting bytes or ref identity reject.
- REQ-SCV-GHQ-002: bounded queue, per-repository limits and one active
  lease per ref; deterministic repository fairness and due times.
- REQ-SCV-GHQ-003: persist attempts and monotonically fenced leases before
  dispatch; expired or uncertain work enters reconciliation, never an
  unguarded second mutation.
- REQ-SCV-GHQ-004: exact owner/fence/current-deadline completion; observed
  published/conflict outcomes retain a receipt digest and matching/different
  candidate OID, never imply acceptance.
- REQ-SCV-GHQ-005: durable CAS under the existing local SCV owner; restart
  reloads the same job identities, attempts and outcomes.
- REQ-SCV-GHQ-006 (follow-on): deployed worker reconstructs the exact
  admitted request, revalidates grant/base, uses existing guarded topic
  transport, handles provider uncertainty, bounded backoff and operator
  replay; demonstrate five requested failure cases on an authorized test
  repository. No remote mutation in the local queue slice.
