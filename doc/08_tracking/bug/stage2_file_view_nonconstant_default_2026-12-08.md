# Stage 2: native cross-module file-view default argument unavailable

**Status:** CLOSED (2026-12-21 — Stage-4 default sharded 4-arg file_view probe passed FV_OK). Real failed-before native build, admitted repaired Stage 2, and Stage-4 `p4/simple` (`dd6ad615d4f`) default sharded native-build verification (`doc/08_tracking/evidence/rel100_p4_stage4_bugclose_2026-12-21.md`).
**Source:** afd525fe00bb032eb64c21502f132f4d093a9cdf.
**Producer SHA-256:** 5379acc4493e8b64b93637bc7152f898703442502b1508602a0c1e53f114b3b9.
**Target/backend:** x86_64-unknown-linux-gnu LLVM, core-c-bootstrap.
**Owner:** compiler cross-module default argument lowering; affected
src/lib/nogc_sync_mut/sffi/dynlib_exact_admission_v1.spl.
**Plan:** A2 / C2 / C5.

The full Phase 2 native build compiled 1,740 files and collected two HIR
failures, aggregate exit 1. This owner reported that read_only_file_view_open_v1
omits argument 5 whose default is not a call-site constant; a cross-module/native
call cannot evaluate it. The intended value is the exported 256 MiB
FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1, not a new or relaxed budget.

Scoped source-compatible repair: pass the existing exported constant explicitly
at all three calls in the affected owner. Do not change read policy, admission,
or bounds. The compiler default-expression limitation remains open for other
callers. Run the existing dynlib_exact_admission_4os and file-view bounded
specifications with an installed runner; retain a native before/after failure
receipt. No provider qualification or closure is inferred from a successful
native compile alone.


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

## 2026-12-19 Verification Update (`p1vp-v3`, `linux_aarch64`)

- **Verdict:** `verification_pending` (`source_sha=84a3d6579e0`).
- `SEED_TIP` (`59dced1d...`): `cross_module_const_default_arg_repro_spec.spl` `5/5 PASS`, `cross_module_const_default_arg_prevention_spec.spl` `7/7 PASS`, `dynlib_exact_admission_4os_spec.spl` `7/7 PASS`, `read_only_file_view_bounded_beneath_v1_spec.spl` `5/5 PASS`, `read_only_file_view_native_spec.spl` `2/2 PASS`.
- `STAGE2_TIP` (`7c977372...`): 4-arg `read_only_file_view_open_v1` probe (omitting 5th non-constant default) PASS under `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 --threads 1` (`NB_RC=0`, `FV_OK`, `RUN_RC=0`), while default sharded `hir-shard` (`0/7@0`) exited 1.
- **Remaining:** Stage 2 sharded `hir-shard` verification and Stage 4 installed test runner qualification.
