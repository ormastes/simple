# P4 source admission and compiler imports block ABI regression execution

Status: open (reopened 2026-12-23: the memory half is not fixed). Earlier: verification_pending (PR #17787 memo fix landed in `ae6b78f3`, Stage 4 native re-measure pending for `5C-4b`).

## Reproduction and immutable evidence

Candidate checkout `C:/dev/lanes/windows-abi-frozen-20261130`, HEAD `29393a37cfaa5577ac032119c01cfa5ddcdb8722`, explicit base `20923353ee99311cb7877c999533e0f1bd853220`. Nine approved production deltas plus two unchanged ABI specs were committed privately; HEAD and all eleven SHA256 values remained unchanged before/after. Twelve reviewed diagnostic source/test aliases were materialized; this is not whole-checkout admission certification.

Published Windows RC.71 P4 SHA256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f` ran the original `test/01_unit/compiler/interpreter/global_string_intrinsic_abi_spec.spl` with explicit frozen cwd, SIMPLE_PROJECT_ROOT, SIMPLE_LIB, and SIMPLE_EXECUTION_MODE=interpret. The one attempt allowed 1200 seconds, process-tree RSS6GiB, host-free4GiB. No P1 fallback or native rebuild was used.

Cold admission produced no stdout through 1021 seconds. Its Git listing scanned104150 rows, cold replay applied48559 events, and the resulting authenticated inventory had48305 entries. (48305 is the entry count, not the input-event count.) Three full decode progress sequences appeared. Admission completed without snapshot drift. Compiler import parsing then reached255/525 files,255 succeeded,0 failures reported, before the external RSS guard stopped the process after1094.4seconds at6211.6MiB aggregate process-tree RSS. Minimum host free memory was30767.4MiB. Zero ABI assertions executed; the dependent two-case HIR dispatch spec was not run. This is unverified execution, not a test assertion failure or PASS.

Evidence under `C:/dev/simple/build/verify/windows-whole-tests-20261130/io-boundary/string-intrinsic-p4-frozen`: runtime-pins.sdn, pre-pins.sdn, post-pins.sdn, stability.sdn, unit.stdout.log, unit.stderr.log, unit.result.txt, terminal-receipt.sdn. Preparation/captured bytes and alias target hashes are under sibling `frozen-prepare`. The artifact runner is `run_string_abi_p4_frozen.py`.

## Bounded source diagnosis

1. `src/app/compiler_entrypoint/inventory_events.spl:440-500` performs per-listing-row validation and, for each admitted source, exists/read/digest/event work. `inventory_scratch.spl:18-63` creates and promotes only one file event per transient scope; it explicitly avoids accumulated event-array promotion. This supports a broad cold-file-work candidate, but does not prove a quadratic row scan.
2. `src/lib/scv/compile_source_inventory.spl:285-352` tries the unique-create initializer, then falls back to the indexed serial-compatible reducer for duplicates/mixed/invalid batches. The observed per2000-event progress proves this attempt took that fallback. `compile_source_inventory_core.spl:432-450` refuses the fast initializer on duplicate identity/noncreate/source/validation.48559 events versus48305 surviving entries is consistent with duplicate or mixed-event churn; exact refusing event has not been isolated. The fallback uses Dict positions and singleton reducer state, so a claim that it linearly searches the whole inventory per event would be unsupported.
3. `compile_source_inventory.spl:466-508` splits the complete wire inventory, splits every row into seven fields, parses length, validates digests and identity ordering, and constructs entries. `:1010-1034` reads and SHA256-verifies the complete immutable blob before each decode. Three complete decode sequences are direct evidence of repeated full-generation work, not proof of the exact call chain or retained allocation owner. Existing scoped-reader/memo ownership safeguards must remain intact; do not replace authenticated reads with source-capture trust or waive hashing.
4. RSS rose from about1375MiB after admission to6211.6MiB during compiler import parse, while255/525 files had parsed. The resource failure belongs to the later compiler closure load; it must not be mislabeled as SCV scan memory. Exact allocator retention remains unprofiled. The earlier `windows_scv_inventory_cold_init_memory_2026-11-07` already separates closure-load RSS from admission and has another active owner; this record adds immutable P4 direct-spec evidence without taking its claim.

The four inspected SCV source files match the frozen candidate byte-for-byte and have no Git diff between the declared published-P4 source commit `8d226d6a95bdcd854be5c912e1ffa54781485a84` and candidate HEAD. `frozen-prepare/performance-source-pins.sdn` retains SHA256 values. This ties the algorithm discussion to the declared producer source, while the precise dynamic call stack remains unprofiled.

## Proposed next work, pending review

Inspect existing authenticated-generation read-count/cost hooks and ownership-aware memo usage at the actual admission call sites to explain three decodes. Identify the first fast-path refusal using already captured events or a narrow diagnostic design; preserve ordering and first-error behavior. Separately profile compiler parse/import allocation retention with the same immutable inputs and guards. Any optimization needs differential correctness tests for malformed rows, duplicate/mixed events, hash failures, scoped ownership, and identical source membership. No further native/P1 tests or speculative code changes are authorized by this record.

## Scope and limitations

This bug records both phase costs with a clear boundary. It does not mark the ABI repair fixed, does not qualify a rebuilt artifact, and does not weaken source authority. Related historical SCV cold-latency reports and the2026-11-07 closure-memory report are context, not evidence this published P4 failure is resolved. Per-bug provider token telemetry is unavailable; no guessed values are asserted.

## 2026-12-18 Lane W1 Windows Verification (`3f7adfedb100`)

- Re-verified `test/01_unit/lib/scv/compile_source_inventory_decode_once_spec.spl` on Windows x86_64 (`cargo-w1/debug/simple.exe run`): `4 examples, 0 failures` (exit 0).
- Held at `fix-implemented-verification-pending` under `blk_w4_p4_rebuilt_scv_remeasure`: deployed Stage-4 binary (`rc.71`) still predates `ae6b78f3`, so rebuilt P4 cold SCV / closure RSS re-measure remains pending.

## 2026-12-23 w5a-lane3 Update (`63867a0a3d88bc791b760e216578efddff020026`)

- `P3A` (`66a954badd2d8256bacdff5fa3aaa0f88faa0ef755561601dfdc71dbcb9f24cd`) exited `2` with `CORE-E-OPTIONAL-TOOL` (slim-core).
- `SEED` (`f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`) `--mode=interpreter` (`stage=seed`) passed `compile_source_inventory_decode_once_spec.spl` (`4/4`) and `inventory_cold_init_zero_dict_copy_spec.spl` (`3/3`). No full compiler-closure import attempted.
- Normalized `w4_p4_cold_scv_remeasure` `route_ref=primary`; kept `verification_pending` for `5C-4b`. Evidence: `doc/08_tracking/evidence/wave5a_lane3_2026-12-23.md`.

## 2026-12-23 vpclean-ci

Reopened. PR #17787 fixed the repeated inventory decode. The memory of the
compiler import is not fixed: on 2026-12-19 a Windows Stage 2 that contains the
fix (source `2c324509efa`) grew to 56,349 MiB while it ran
`native_build_worker_exit_receipt_spec.spl`. The report was more than 6 GiB.
See also `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13`.

Evidence: `doc/08_tracking/evidence/vpclean_ci_2026-12-23.md`.
