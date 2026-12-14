# Standalone trace parent qualification

TODO 1255 remains open. The ordinary test command still refuses trace mode.
The standalone source entry is `src/app/test_runner_new/trace_qualification_main.spl`.
Run it from the root of a dedicated clean checkout. A successful launch
writes TestDB and the test report. Use a fresh checkout for each independent
revision and preserve the resulting evidence before switching revisions.

## Inputs

Use the approved worker executable and Simple DB CLI as absolute paths.
Supply the authorized subject, expectation, lane and shard identities.
The digest argument must be the expected lowercase SHA-256 of the exact
selected bytes, prefixed with `sha256:`. Pass one repository-relative
`_spec.spl` path. Arguments after the separator go through the runner parser.

```text
PARENT --qualify-trace-parent WORKER DB_CLI SUBJECT EXPECTATION LANE SHARD sha256:HEX -- OPTIONS SPEC
```

The parent must receive `SIMPLE_TRACE_CASE_EVENTS=1`,
`SIMPLE_TRACE_GIT_HEAD`, `SIMPLE_TRACE_GIT_TREE` and the complete frozen
inventory environment consumed by `trace_inventory_binding.spl`. Do not
inherit a framework result file or inject private worker arguments.
Use a single sequential interpreter selection without caching, session
sharing or a daemon. The entry does not change resource limits. The V1
configuration check rejects unresolved worker caps.

## Evidence

Run `sh test/01_unit/scripts/trace_qualification_entry_test.shs PARENT`
to test refusal on an inherited result path. The compiler-library
interpreter reached this refusal and separately refused missing inventory.
Neither result establishes successful dispatch.

For deployment, verify both a failing and a passing spec on distinct clean
revisions. Match each stored case, configuration, revision and worker
receipt to its input. Check the framework inventory cost and stale-writer
refusal. Preserve any saved run if report publication or cleanup fails.
Do not infer that an error means no database mutation occurred.

## Isolated source checks

Use `test/fixtures/trace_inventory_cost/main.spl` to time the frozen
source inventory and Git verification separately. Supply the same SCV
and Git environment as the parent plus three explicit values.

- `TRACE_BENCH_ROOT` is the physical Git checkout root.
- `TRACE_BENCH_SPEC` is the repository-relative spec selected for the run.
- `TRACE_BENCH_SHA256` is its lowercase SHA-256 without a prefix.

The fixture prints TRACE_INVENTORY after reopening the inventory. Only a
subsequent TRACE_GIT line and exit zero establish content verification.
This diagnostic does not launch a worker or write TestDB.

To test reader visibility in a separate source tree, pass the command
prefix to `sh test/01_unit/scripts/trace_bounded_reads_test.shs`. It copies
the file reader outside the private import baseline and invokes the
compiler snapshot metadata reader against a five-byte file.

On 2026-12-15 the Linux compiler-library interpreter reopened 106 frozen
sources (1,302,553 bytes) in 8,889 ms. The process timed out at 240.01 s
with peak RSS 105,116 KiB before completing Git content verification.
The negative control rejected a different commit after inventory admission.
The standalone entry with the pinned fixture stopped at the unavailable
V4 process provider without creating the TestDB directory. These are
interpreter observations. Deployed parent qualification remains open.
