# P3 remaining work after the 2026-12-01 parallel sweep

Snapshot of release/1.0.0 P3 work that the 2026-12-01 sweep could not close.
Landed in that sweep: #13212, #13216, #13230, #13249, #13258, #13264, #13280, #13288.

## Open items

1. **core-lib-purity residue** (`scripts/check/check-core-lib-purity.shs`).
   On 2026-12-01 the gate reported 44 new violations. Four lanes, `work/p3-purity{A,B,C,D}-20261201`, are moving or splitting most of them.
   Files skipped because the fix needs a redesign or has too many importers:
   - `common/task_runner/distributed_operation_journal_v2.spl`: host WAL, lock and file calls run through most functions, and it has 146 references.
   - `common/task_runner/analysis_single_flight.spl`: it probes the filesystem inside `attach_waiter`, and `__init__` and `scheduler` re-export it.
   - `common/spec/evidence/format/file_capture.spl`: about 35 test importers call the impure `capture_file`.
     The fix is to split `capture_file` and `file_json_to_evidence` into a host-tier `file_capture_io.spl`.
   Any further skips from the purity lanes get added to this list.
2. **seed-extern-registry**: 64 new unregistered `rt_*` externs need registration in the Rust seed, and 172 baseline rows are stale.
   Blocked: seed changes are held for the Fable review after 2026-12-04.
3. **bodyless-block-parity**: native-build diverges on `shapeB` and `shapeD`.
   Blocked: needs native-build, which is unavailable on the Windows dev host.
4. **sffi-v2-authority**: about 14 of the 44 aggregated guards fail, and the run times out at 1500s on Windows.
   Needs a separate multi-lane effort.
5. **Held seed commits**: `work/p3-y1`, `y2`, `z1` and `w1-20261130`, `work/p3-x3-20261129`, and PRs #12538, #12572 and #12573.
   Blocked: Fable review after 2026-12-04.
6. **Strict `use` default**: the census stands at 31.
   All remaining files are owner, deleted-API, CSS or no-definition cases. Owner decision: flip the default only when the census reaches 0.
7. **CSS/HTML/browser work**: postponed by the owner.
8. **MCP CLI passthrough argv conversion**: a follow-up to #13179, which added quoting and validation.
   Convert the shell-string assembly to argv passthrough, with contract spec `mcp_cli_argv_passthrough_contract_spec.spl`.
   Bug: `mcp_app_vcs_tools_shell_injection_2026-12-01`, fix-implemented-verification-pending.
