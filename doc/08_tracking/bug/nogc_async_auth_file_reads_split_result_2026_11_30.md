# Remaining no-GC async auth owners split fallible reads

Status: fixing, owned by `codex-nogc-async-auth-20261130`; no merged or production
qualification claim.

## Original evidence and scope

The frozen `edb548cd1500a2df847aafbea1ffa4b8c1c10e74` Windows whole-source-doc
baseline reported zero passed and two failed examples in each of
`src/lib/nogc_async_mut/security/auth/credential_store.spl` and `env_config.spl`.
The four strict-HIR reasons reject `split` on a `Result` before example execution.
Source remains an independent physical owner pair, not an alias to the four
owners fixed under [the earlier auth read bug](auth_file_reads_split_result_2026_11_30.md).

The baseline log is retained in the common evidence checkout at
`build/verify/windows-whole-tests-20261130/campaign-local-p1/stdout.log`.
Producer: local P1 `simple-local-20261130-lazy5.exe`, build
`156d68b87ed07d900f0ee4b354a390bd026bf5f0`, SHA-256
`6a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b`.
It executes the canonical Simple runner, without the Rust test-runner override.

## Owning contract and repair

The APIs are synchronous credential lookup and template loading. They now use
the same explicit defining one-shot `File` owner as the established earlier
repair, preserving global configured-family selection and the async IO provider.
An existence check cannot prove a later read succeeds.

- Optional credential read failure returns empty text, preserving absent lookup
  and no credential handle.
- Missing templates retain the existing not-found `Err`.
- Existing but unreadable templates return descriptive `Err`, without unchecked
  unwrapping, panic, or secret-value disclosure.
- Valid file parsing and defaults remain unchanged.

The source edit waited for the parent's frozen combined P4 checks to terminate.
No compiler ABI owner, prior auth owner, or shared contract fixture was modified.

## Verification plan and limits

`test/02_integration/security/nogc_async_auth_file_read_results_spec.spl` runs
four parent scenarios: the original two source examples for each owner (four
examples total), then the two existing synthetic real-file contract fixtures
against these exact owners. Each source example executes once. Missing files,
invalid UTF-8, successful credential handles, and parsed template defaults have
real oracles; no prior owner green is replayed.

Phase1 interpreter evidence cannot qualify native behavior, configured resolver
parity, production runtime, or MC/DC probes. Per-bug provider token/cache usage,
comparable cohort average, and usage ratio are unavailable.

## Focused verification

The first repaired regression run exited zero in 126.19 seconds. It declared
four parent scenarios, executed four, passed four, and reported zero
failed/skipped/blocked/dropped. The source-example scenarios each reported
two total, two passed, zero failed and zero errors, so all four original
failed examples executed once. The two contract scenarios checked real
synthetic missing/invalid-UTF8/valid files and child completion markers.
The earlier four owners and their passing cases were not replayed.

The canonical documentization command generated one complete manual with zero
stubs and current source provenance. A single final scan with
`--no-cache --deny-severity blocker` exited zero: score 93/100, current mirror,
zero blockers. Five nonblocking maintainability/evidence findings remain
visible. No functional green was rerun during manual generation or scanning.

Evidence under the common checkout:
`build/verify/windows-whole-tests-20261130/nogc-async-auth-results/` contains
`regression.log`, `documentize.log`, `admission.log`, `validation.sdn` and the
exact owned-file/hash manifest. The source repair remains `fixing` until
the parent lands its reviewed PR; this is not a release qualification receipt.
