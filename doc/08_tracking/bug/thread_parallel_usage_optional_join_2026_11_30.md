# Parallel thread Usage must unwrap optional join results

- **Status:** FIXED — reconciled with `bug_db.sdn` (`fixed`) on 2026-12-11; header previously read: OPEN (P3) — fixing

Frozen Windows source-doctest evidence reports three passing examples and one failure: Example 2 adds `Option::Some` values as integers. `ThreadHandle.join()` intentionally returns an optional result and consumes the handle. The two no-capture workers each return 100; the documentation should unwrap these known results before adding them.

The focused regression extracts only Example 2, checks both 100 results and sum 200, then verifies repeat joins return None. Parent ownership, isolated worker results, and deterministic combination remain unchanged. The other three previously passing examples are preserved without replay.

Accepted functional evidence: three cases passed across two bounded runs. The first run passed both File cases but the thread harness stripped an inline comment and failed before execution; after the extractor fix only the thread case ran and passed, including consumed-handle rejection. No green cases were replayed. Runtime bodies remain unchanged; native provider and MC/DC are unqualified.
