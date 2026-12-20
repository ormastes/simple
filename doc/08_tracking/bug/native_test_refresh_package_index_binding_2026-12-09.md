# Native test refresh: source and package-index authority must advance together

Attempt-4 admitted compiler `5113610940bf...` and standalone runner
`5b8d42eb8d16...` attempted the dictionary spec at `e928d2a65fa`.
Default daemon mode refused native execution. Direct native mode
(`--no-session-daemon --no-cache`) selected a 133-file closure, but both
workers returned `SCV-E-ADMISSION: inherited-package-index-binding-mismatch`
before claiming work. No dictionary assertion executed. Log SHA-256:
`933a917a5aa501b8351c60d6fd9d8cfc29ddd026171b8d9f9e4bc68102e1e005`.

Astra traced the route: native-test compile arguments include
`--refresh-source-authority`. The coordinator used a source-only acquisition
and publication, retaining the earlier package-index environment. Initial
CLI admission may include broad `src` while refresh uses selected roots; the
scope may differ even at the same Git commit. The inherited admission owner
correctly rejects a mixed snapshot/index. The log does not identify which
particular binding field mismatched; the cross-revision diagnostic is not
qualification.

Repair candidate: reuse `compiler_entrypoint_admit_v1` for the refreshed roots,
then reopen and validate the exact published source handle needed by the
coordinator's warm receipt. Retain stale complete-graph refusal and explicit
cold rebuild policy. A failed paired admission returns before spawning.
Do not weaken the inherited check or substitute a source-only authority.

Executable regression: `test/fixtures/compiler/package_index_refresh_native_probe.spl`.
Build it with the changed native producer and execute in a fresh committed
fixture containing `src/app/main.spl` and `src/other/main.spl`, using a private
`SIMPLE_CACHE` and `SIMPLE_SCV_INVENTORY_COLD_INIT=1`. It requires both broad and
narrow scopes to admit, a changed revision and package index, and the actual
inherited admission read to match the refreshed source handle. Also execute
the original native spec via the standalone runner and require actual
assertions, not merely a successful compiler process. No automatic cold
graph admission or fallback is permitted. Execution remains pending.

## Executed scoped regression

Candidate source `82b75c0f18a6e9f765694496c15484408df6e94f` was compiled
by the attempt-4 admitted native producer SHA `5113610940bf...`. Its build
log records the published executable (SHA-256
`261848298cdd8c3cb5ad2f2b68785fcc20f3f9e335975ef47c33e96db835db4d`).
The outer compile command later terminated with status 143; no successful
build-row or installed SDK qualification is inferred from it.

The retained executable actually ran from isolated committed fixture
`2889413d587d61cce33ba4a15f941227d7ee8d46` with a fresh private cache and cold
source inventory. It returned exit 0 and printed `PASS
package_index_refresh_native_probe: two source scopes, two bound index digests`.
Output SHA-256 `9ffcf578275a03230f1881a56b50ebc5dc39b9cf64a7e9d2778c7f19e378221d`.
This proves the paired helper and inherited check on two real source scopes
in one process; the standalone native runner and actual spawned workers
remain to be qualified using a complete compiler CLI.
