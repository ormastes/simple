# The retry delay takes any Retry-After value of the server

**Status:** open. Found 2026-12-23 while searching for work lost in the merge
83b2e1fecff (August). Read in the code, not run.
Its callers are `WithRetryModel` at lines 134 and 136 of the same file (the persistent
and the ordinary retry) and specs.

`getRetryDelay` in
`src/app/llm_caret/claude_full/services/api/withRetry.spl` returns
`retryAfterHeader.to_i64() * 1000`:

- the value ignores `maxDelayMs`, so a server can ask for a wait of years;
- a value that is not a number, such as a date, is not refused;
- `pow2(attempt - 1)` is multiplied before the limit is applied, so a large
  attempt number can overflow.

**Fix:** `parseRetryAfterMsCapped`, `saturatedExponentialDelay` and
`clampDelayWithJitter` in `c79fa93cfca`, same file. Its digit value came from
`ch.to_i64()`; check that against today's meaning of `to_i64` first.
Note: `src/app/llm_caret` is frozen in `config/check/frozen_migrated_sources.sdn`
(`simple-caret-llm-caret`); fix must land in the destination repo or with explicit
frozen-legacy approval.
