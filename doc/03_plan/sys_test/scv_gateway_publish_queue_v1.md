# SCV durable queue local acceptance

REQ-SCV-GHQ-001..005: use synthetic immutable prepared identities to test
deduplication/conflict, fair selection, bounded capacity, stale fence and
restart transition; exercise real local SCV store CAS and canonical decode.
Cross-store outbox admission must verify real existing prepared bytes.
The local worker recovery scenario uses the existing disposable bare Git
authority: create the exact guarded local ref after a durable claim, omit
completion, reopen, and verify the new lease uses only readback and persists
one observation. This scenario is authored, not executed.
REQ-SCV-GHQ-006 live qualification remains open: live authorized test repository, five failure
injections from completion plan §4, no substituted producer or fake receipt.
