# Stage 2: unit action receipt integer parser fails native HIR

**Status:** investigating; failed-before real native build.
**Source:** afd525fe00bb032eb64c21502f132f4d093a9cdf.
**Producer SHA-256:** 5379acc4493e8b64b93637bc7152f898703442502b1508602a0c1e53f114b3b9.
**Target/backend:** x86_64-unknown-linux-gnu LLVM, core-c-bootstrap.
**Owner:** src/compiler/80.driver/driver_build/unit_action_key_v1.spl.
**Plan:** A2 / C2 / C5.

The full Phase 2 native build collected 1,740 successful files and two
independent HIR failures; aggregate exit 1. For this owner, the compiler
reported SPL-PAT-001 at line 286 in _sdn_parse_nonneg_i64_v1:
Some(_) expects Option<T>, found i64 (statement form).
The receipt parser currently matches on text.to_i64() as though it
were optional. The repair must reject invalid and overflowing fields
without changing the accepted ASCII decimal syntax or coercing errors to zero.

Regression: existing unit_action_key_v1_spec.spl receipt parser, including
exact i64 max, max+1, longer overflow, leading zero, empty and negative.
Require actual native compile and installed runner execution; successful
source edits alone do not close this record.
