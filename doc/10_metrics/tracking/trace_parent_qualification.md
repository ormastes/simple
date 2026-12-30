# Standalone trace parent qualification

TODO 1255 remains open. The ordinary test command admits trace mode only by
starting this same parent before runner setup, when all seven pins are set:
`SIMPLE_TRACE_WORKER`, `SIMPLE_TRACE_DB_CLI`, `SIMPLE_TRACE_SUBJECT_ID`,
`SIMPLE_TRACE_EXPECTATION_ID`, `SIMPLE_TRACE_LANE_ID`, `SIMPLE_TRACE_SHARD_ID`
and `SIMPLE_TRACE_SOURCE_SHA256` (the positional arguments below). Otherwise it
refuses and names the missing pins (`trace_public_admission.spl`).

`SIMPLE_TRACE_WORKER` must be the absolute path of `simple_trace_runner`
(`src/app/test_runner_new/trace_runner_main.spl`). That program is both the
parent and the frozen worker. `simple_test_runner` holds no compiler and
refuses both roles with exit code 2 (parent) or 3 (worker). The program is in
no default tool list. Build it by name:
`cross-compile-platform-tools.shs --tools simple_trace_runner`.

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

## Worker wall timeout

The V4 clock starts with the provider request. The runner must observe the
single-file worker exit strictly before its deadline. Startup, test execution
and result writing share that budget. Diagnostic draining and cleanup can
finish later. A missing clock, mismatched deadline or late exit invalidates
the result even when the process returns zero.

The CLI defaults to 900 seconds. A slow test raises the minimum to 600 seconds
and a source timeout directive can raise it further. The effective timeout
must be 1 through 3600 seconds. Qualification should include a delayed
worker with `--timeout=1`. Confirm that the run is interrupted and publishes
neither case evidence nor a source revision.

## Evidence

On completed execution, stdout contains one canonical SDN document with schema
`simple.trace.qualification-receipt/v1`, the persisted `run_id`, verified
`source_head`, `configuration_id`, and `exit_code`. Both a passing run and an
observed assertion failure produce a receipt. Use the reported run ID to
read back the exact TestDB run for `--pre-fix-run` or `--post-fix-run` in bug
closure. Repeat `--post-fix-run=<run_id>` for the reproducer and prevention
specs on each required backend. Select runs from the same candidate revision
with disjoint case and backend pairs in one TestDB snapshot. A single run
covering all required cases still works.

Verified closure requires a completed run with a pinned worker, a frozen
plan and the prepared SSpec inventory. The stored file count and pass/fail
totals must match the reconciled events. A timeout or crash invalidates the
run. A matching Git revision or a digest in the plan alone cannot replace
the inventory. Historical runs remain queryable. Re-run older tests through
the prepared worker to obtain eligible evidence. These checks establish
consistency within TestDB and do not authenticate an arbitrary database.

A closure request validates stored plans, metadata, and events once for
the selected run IDs. It still checks unrelated rows for corruption and
projects cases in caller order. Each request builds a fresh index, including
requests that reuse a TestDB owner.

A Linux compiler-library benchmark selected one failing pre-fix run and
two passing post-fix runs in reverse file order from the same five-run
TestDB. With the same read-only and closure assertions, elapsed time fell
from 123.86 to 41.61 seconds and peak RSS from 110,768 to 109,260 KiB.
These measurements include interpreter startup. Measure the deployed
worker separately.

The resolver and the read-only closure checker require a failing
run from a strict ancestor of the candidate commit. Supply full commit IDs.
If a shallow checkout hides the ancestry, fetch the missing history before
retrying. Both commands ignore replacement refs and reject grafted history.

An infrastructure error emits a diagnostic instead of a completion receipt. If report publication or cleanup fails after saving the run, the
diagnostic includes the saved run ID.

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

## Git content verification after the timeout

The same Linux interpreter fixture completed in 19.46 seconds at 126,056
KiB peak RSS. Inventory admission took 8,987 ms and Git verification took
8,729 ms. The pinned commit was fd792d400640d2d1af3c6e04b3690f5112794a89
and the tree was f6bf7808620912005093073190a2d95010503588.

The parent uses the same Git command lookup as the checkout queries.
It starts one bounded hash-object process per SHA-1 blob between 512 bytes
and the V3 input limit of 16 MiB inclusive. This avoids the interpreter's
per-round SHA-1 cost. The process receives captured bytes on stdin with
filters disabled. The parent checks the receipt digest, input length,
write completion, process result and exact object ID. Small and oversized
inputs and SHA-256 repositories retain in-process verification. The
10-second timeout applies per Git helper. The benchmark also used an
external 240-second process budget.

Binary input, digest and object mismatches, input length, clipped output,
missing root and ordinary no-input capture were exercised. The interpreter
could not launch the pinned DB helper. Repeat that test on a deployed
runner before enabling the public trace path.

## Interrupted worker qualification

After preparation returns a validated run ID, exercise a worker launch
failure and a malformed worker response in separate disposable checkouts.
Keep the reported run ID and the original diagnostic. Reload TestDB and
check that the run has status `crashed`, a terminal timestamp, zero case
counts, no source revision and no case observations. The saved plan should
remain available for diagnosis. Resuming it must fail.

Use a real failing expectation as the control. Its run should complete with
the verified revision, failure observations and failed test history. Test
the stale writer case separately. A conflicting plan or existing observations
must prevent interruption from overwriting another result.

For the pinned helper, suppress stdout after saving the plan. The parent
draws 32 bytes of platform entropy before staging the request. Both processes
derive the same run ID from the exact private request path. Only an
acknowledgment for that ID may authorize dispatch. A missing or mismatched
reply must return an error even when the parent can mark its run crashed.

Check a second run with identical metadata and a distinct path. It must
remain running. A reused path must fail allocation. Missing rows, changed
source, completed runs and conflicting observations must prevent recovery.
Preserve the original error and any interruption failure in the helper logs.
The isolated TestDB spec exercises this boundary. Qualification still needs
a deployed helper with interrupted output and the pinned worker transport.
