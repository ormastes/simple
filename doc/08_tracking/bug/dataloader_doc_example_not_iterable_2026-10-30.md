# dataloader.spl doc example fails under --spl-doctest

- **Status:** FIXED (P2)

- Found by: `test/03_system/app/test_runner/comment_kind_real_src_spec.spl`
  ("passes the example of the data loader library file"), left RED on purpose.
- Repro: `bin/simple test --no-session-daemon --spl-doctest src/lib/gc_async_mut/pure/data/dataloader.spl`
- Result: `FAIL ... (0 passed, 1 failed)`, `Line 22: error: semantic: cannot iterate over this type: Object { class: "DataLoaderIterator", ...}`
- Source: the example at `src/lib/gc_async_mut/pure/data/dataloader.spl:22`
  runs `for batch in loader.iter():` and the interpreter rejects the
  `DataLoaderIterator` object as not iterable.
- Unblock: make `DataLoaderIterator` iterable (or correct the documented
  example). Not a comment-doctest runner defect.
- 2026-10-30: the spec example is now a `skip(...)` linking here (body in
  `check_dataloader_example_passes()`), so a suite sweep is not silently red. To unblock,
  restore it as an `it`.

## 2026-11-30 — supported batching documentation repaired

The frozen Windows whole-test run at
`edb548cd1500a2df847aafbea1ffa4b8c1c10e74` reproduced the original example:
zero passed, one failed, with `DataLoaderIterator` reported as not iterable.
This is not an async-provider failure. Both the inspected Rust seed's
`iter_to_vec` and the Pure-Simple `val_iterable_array` accept builtin
representations and `List`, without a generic custom-iterator protocol.

The example additionally constructed a loader without its `indices` and
`current_index` state, and its printed length comment confused two samples
with four flattened feature values. The supported example now uses the
existing `create_dataloader` factory, checks both exact four-value batches,
and checks empty exhaustion. No production function body or API changed.

The custom `for batch in loader.iter()` spelling remains in an explicitly
illustrative `text` fence with an in-development explanation and the existing
[iterator protocol record](for_in_custom_struct_no_iterator_protocol_2026-06-15.md).
It is not silently rewritten as a `while` workaround or represented as a
working language feature. A source `# @tag:in-development` alone currently
does not affect SPL-doctest verdicts; this repair does not change that runner
contract or add an ignored tag.

Focused regression:
`test/01_unit/lib/gc_async_mut/pure/data/dataloader_documented_batching_spec.spl`.
It extracts the actual runnable fence and executes it after the complete
owner source, matching canonical same-file source-doctest composition.
The selected local P1 executed one scenario and passed it, exit zero,
with test-phase duration 11,442 ms. No previously passing unrelated case
was rerun. The previously skipped system example was restored as an `it`.
A selected literal-helper runner then checked the canonical source-doctest
route once: the real child reported `SPL Doctest: 1 passed, 0 failed, 0 skipped`,
and its parent scenario declared one example, executed one, passed one, and
reported zero failed/skipped/blocked/dropped, with exit zero in 141.97 seconds.
This separate integration criterion verifies fence extraction and transport,
not just the already checked batching body. It did not execute unrelated
examples from the multi-case system file. Its retained report is
`build/verify/windows-whole-tests-20261130/dataloader-docs/selected-system.log`.

Producer: `C:/dev/keep/seeds/simple-local-20261130-lazy5.exe`, build
`156d68b87ed07d900f0ee4b354a390bd026bf5f0`, SHA-256
`6a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b`.
The default canonical Simple runner used interpreter mode with
`--no-db --no-session-daemon`; `SIMPLE_TEST_RUNNER_RUST` was unset.
Retained log:
`build/verify/windows-whole-tests-20261130/dataloader-docs/fixed.log`
in the shared evidence checkout. This is explicitly seed diagnostic
evidence; MC/DC probes, native execution, iterator qualification, and
whole-suite convergence are not proven by this check.

The documentation repair remains `fixing` until its reviewed PR is merged.
The custom-iterator feature is not closed by this documentation correction.
Per-bug provider input/output/cache-read/cache-create token usage,
comparable cohort average, and usage ratio are unavailable.

Both changed specs have canonical mirrored manuals with current source
provenance. The new batching unit manual generated one complete document,
zero stubs, and passed `sspec-maintain scan --deny-severity blocker` with
score 93/100 and zero blockers. The existing system manual was generated
once after promotion, reviewed, and passed the same gate at 84/100 with
zero blockers. Its four active scenario rows are authored inventory, not
four execution results: only the promoted DataLoader case was exercised
by the selected system-contract runner. Existing nonblocking documentation
findings remain visible; no unrelated scenario or functional green check
was replayed for manual generation or scanning.

## Verification 2026-12-07 (ARM64 Linux, goal-a2-a2-6)

- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/lib/gc_async_mut/pure/data/dataloader_documented_batching_spec.spl`: 1/1 PASS
  - `test/03_system/app/test_runner/comment_kind_real_src_spec.spl`: 4/4 PASS
