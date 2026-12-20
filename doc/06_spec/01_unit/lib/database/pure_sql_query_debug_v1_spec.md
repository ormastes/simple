# PureDatabase query debug privacy

[Executable unit spec](../../../../../test/01_unit/lib/database/pure_sql_query_debug_v1_spec.spl) · [Unified debugging design](../../../../05_design/simple_unified_debugging_evidence.md)

Database and debugger maintainers use these seven cases to check what a
PureDatabase query can contribute to diagnostic evidence. They cover the
template and bind shape helpers for REQ-015 and REQ-017. The tests use
in-memory strings and typed values. They need no database connection.

## Run the checks

From the repository root with the self-hosted tools installed, run
`bin/simple test test/01_unit/lib/database/pure_sql_query_debug_v1_spec.spl`.
Expect seven passing examples.

| Input | Required observation |
| --- | --- |
| A quoted name, integer and mixed bind list | Values disappear. The shape is `text,integer,null`. |
| Doubled quotes, empty strings, UTF-8 text and decimals | Each literal becomes one `?`. Equivalent statements keep the same template and the line comment disappears. |
| Block comment or hexadecimal suffix | The whole template becomes `?`. |
| Real, blob and boolean binds or no binds | Only ordered type names remain. No binds produce an empty string. |
| Double quotes or unfinished single quotes | Unsupported quoting yields `?`. Unfinished quoted content stays redacted. |
| Backslash immediately before a single quote | The whole template becomes `?` before tokenization can expose a suffix. |
| `NULL` and mixed-case null literals | Each becomes `?`. The identifier `nullable` remains unchanged. |

## Limits and recovery

The template retains schema identifiers and normalizes spacing. Use it only
for the PureDatabase dialect. These checks do not exercise the query observer,
timing or service integration. On a failure, withhold the affected evidence,
check the token kinds in the PureDatabase lexer and reproduce with synthetic
values. Never include original queries or bind values in failure reports.
