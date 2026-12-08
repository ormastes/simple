# SCV durable queue local acceptance

REQ-SCV-GHQ-001..005: use synthetic immutable prepared identities to test
deduplication/conflict, fair selection, bounded capacity, stale fence and
restart transition; exercise real local SCV store CAS and canonical decode.
Cross-store outbox admission must verify real existing prepared bytes.
REQ-SCV-GHQ-006 remains open: live authorized test repository, five failure
injections from completion plan §4, no substituted producer or fake receipt.
