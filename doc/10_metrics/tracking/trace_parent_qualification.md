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
