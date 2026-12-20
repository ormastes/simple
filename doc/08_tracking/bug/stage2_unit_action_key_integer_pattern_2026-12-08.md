# Stage 2: unit action receipt integer parser fails native HIR

**Status:** CLOSED (2026-12-19, Wave C W2: verified at `c1f6d40415a5` via `SEED_TIP` `unit_action_key_v1_spec.spl` 16/16 PASS, `unit_action_key_integer_parser_prevention_spec.spl` 2/2 PASS, `buildrunner_offload_dispatch_spec.spl` 3/3 PASS, and `STAGE2_TIP native-build --backend llvm --entry-closure --source src` compiling `unit_action_key_v1.spl` with `BUILD_EXIT=0`, `RUN_EXIT=0`). See `doc/08_tracking/evidence/wavec_w2_stage2_native_p1_2026-12-19.md`.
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


## Repaired native build evidence

Source: 97e764b629a3b59617d3a1b5e04b061592c0a733.
LLVM native build: 1,743 compiled, 0 cached, 0 failed; compile 535.3 s,
link 32.8 s. Stage 2 sanity returned pass; receiver and positional
Stage 3 route checks returned PASS. Admitted compiler SHA-256:
bccfa45a5d8914cb2d7213ac44c2316c340f5411b0fbfd78dbb989fa3791e9d8.
The subsequent compiler CLI / runner matrix stopped at a distinct worker
argv-routing failure (bare --entry dispatch, no MIR verdict). No installed
regression PASS or Phase 3/4 qualification is claimed.

Astra reviewed the exact two repair files against the admitted historical
source and found no P0/P1. A second native build from the subsequent
worker-route repair pin 5662ddc79fe also compiled 1,743 modules with zero
failures (549.9 s compile, 37.5 s link); its separate admission is pending.

## Concurrent release integration

Release PR [#15533](https://github.com/ormastes/simple/pull/15533), merged
at 59d1d030693, independently landed repairs for these same two blockers.
Keep its implementation rather than overwrite concurrent work. The
historical native build receipts above belong to the original source pins,
not to the release's independently integrated implementation. This PR adds
the sealed historical records and public receipt-parser boundary cases;
current-release installed verification remains pending.
