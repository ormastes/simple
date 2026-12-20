# File Usage needs portable isolated writable paths

- **Status:** FIXED — reconciled with `bug_db.sdn` (`fixed`) on 2026-12-11; header previously read: OPEN (P3) — fixing

The frozen Windows baseline reports two passing examples and two failures. Static Convenience successfully writes and reads `/tmp/io_test_static.txt`, but `File.exists` returns false. A source-bound diagnostic using a unique actual host TEMP path passes all five operations. This is concrete Windows provider/path inconsistency debt; no provider body or runtime ABI repair is claimed here.

Seek and Rewind's baseline `?` early-return did not recur in the current source-bound exact example, with original `?` operators preserved: `seek-original-try-ok` was observed. An earlier unwrap-instrumented diagnostic alone was insufficient to establish this.

Only the two baseline-red examples receive isolated roots from `secure_temp_dir`, using TEMP when available, then TMPDIR, then `/tmp`. Original `?` operators and meaningful existence, content, and seek assertions remain. The two old green examples are not replayed. ReadWrite mode 2 already creates files; no precreation requirement is invented.

Evidence is retained under `build/verify/windows-whole-tests-20261130/thread-file-red/`: the external-checkout diagnostic is invalid for acceptance; owned original/static and original-try/seek logs establish the distinctions above. New portable examples need a final source-extracted regression.

Accepted functional evidence: three cases passed across two bounded runs. The first run passed both File cases but the thread harness stripped an inline comment and failed before execution; after the extractor fix only the thread case ran and passed, including consumed-handle rejection. No green cases were replayed. Runtime bodies remain unchanged; native provider and MC/DC are unqualified.
