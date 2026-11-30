# Package manager installation and registration manual tests

Latest runtime attempt: the documented fresh-inventory unit-directory route
timed out at 180 seconds before any spec verdict, after five inventory decode
pass starts. Sources remained frozen. See
[the diagnostic record](../../bug_report/package_manager_candidate_execution_2026_11_30.md).
The manual was not rerun against the same unchanged startup path. No execution,
capture, docgen, maintenance, or coverage PASS follows from discovery/routing.

Status: AUTHORED_UNRUN, 2026-11-30. No admitted general-purpose Simple runtime
was available in this lane. Native SSpec execution and `sspec-maintain scan`
have not run. A candidate-only docgen startup diagnostic was attempted below;
it did not reach help or generation. The companion manual is authored, not
generated execution evidence. No capability or readiness PASS is claimed.

## Candidate diagnostic and concrete startup defect

One invocation used
`D:/t/p4-msvc-rc/release/simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe spipe-docgen --help`
from the isolated package-registry worktree, with `SIMPLE_LIB` pointing to its
`src` and `SIMPLE_CACHE_DIR` pointing to
`build/package-manual-diagnostic/cache`. The parent checked SHA-256
`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`
against the adjacent `PROVENANCE.sdn` (Phase 4 full CLI, source `8d226d6a95b`).
No separate admission was established; this is candidate diagnostic evidence.

Concrete defect/todo: `spipe-docgen --help` triggers broad source loading rather
than bounded help startup. Observed closure: 2,069 files; loaded source count:
2,844; parse progress still 328/2,069 at 34,311 ms. The owned diagnostic process
was stopped after this bounded observation, exit 1. No help text, generated
manual, spec execution, or maintenance verdict was produced. Repair native
cached docgen/help dispatch before treating this as a normal manual-generation
path. Do not repeat this unchanged diagnostic. This is not an SSpec failure.

Executable owner: `test/03_system/app/pkg/feature/package_manager_manual_spec.spl`.
Manual mirror: `doc/06_spec/03_system/app/pkg/feature/package_manager_manual_spec.md`.
Captures/retained owned fixtures:
`build/test-artifacts/03_system/app/pkg/feature/package_manager_manual/`.

| Requirement | Contract | Scenario | Current coverage boundary |
|---|---|---|---|
| REQ-PKG-MANUAL-001 | Create publisher repository with real package content | Create repository, commit, independently read committed source with Git | Local host Git fixture; no remote GitHub creation claim |
| REQ-PKG-MANUAL-002 | Submit unverified local development registration and retain request identity | Production `register_local_submission`, independently parse persisted SDN, assert identity/status/authority, retry idempotently | No publisher authentication, namespace admission, or public registration claim |
| REQ-PKG-MANUAL-003 | Install actual payload, fail without fabricated success | Production `do_install`, read installed file/lock; unsupported registry refusal; missing archive exits nonzero | Local development path installs only; no authenticated archive claim |
| LOCK-01 | Replay exact Git commit on cold and warm cache after branch movement | Real two-commit Git fixture, production resolver, independent Git HEAD and payload checks | Authored host fixture, execution pending; requires isolated explicit storage |

Run on a qualified self-hosted runtime with Git installed. Set `SIMPLE_BINARY`
to that executable for the command-status scenario. Production installation
currently invokes `ln`, `cp`, and `rm` directly with argument arrays, so
hosts need those tools on `PATH`. Cross-platform success must be
measured rather than inferred. Fixtures use unique directories under the owned
artifact root and remain for diagnosis; no global cache or user directory is
deleted. Git fixture commits disable signing and override author identity only
for that invocation. They never alter user Git configuration.

Registration creates its own local `registry.sdn` with `id: manual.fixture`,
`protocol: 1`, and `status: development`, then calls the production registration
function. Its independent SDN read checks `simple-registry-registration/1`,
request/package/registry/repository identity, `status: submitted`,
`authority: local_development`, and typed `identity_verified: false`. It retries
the same request and checks stable record path/ID plus `reused: true`. No live
registry or GitHub token is used; a declarative repository URL proves no remote
ownership. A submission record does not prove admission or installability.

For Git replay set `SIMPLE_USER_STORAGE_ROOT` to an absolute isolated path
strictly below `build/test-artifacts/03_system/app/pkg/feature/package_manager_manual/`.
The scenario refuses an ambient user cache and does not change process
environment or delete objects. A unique source repository supplies commit A,
then main moves to B. The cold cache must check out A; the warm replay must
retain the same path, HEAD, and source. This calls the resolver, not the full
frozen installer; frozen-input behavior remains in the correctness lane.

Execution order: repository fixture; local install; local development registration;
cold/warm Git replay; unsupported-registry refusal. Scenarios are independent
and do not share fixture state.
The refusal case is a temporary baseline contract: when registry installs are
implemented, replace its missing-provider condition with an explicitly
unconfigured fixture, keeping the no-fabrication assertions.

Primary three flows are visible; refusal detail is folded. Exec capture is
explicit and does not substitute for status/payload assertions. Once an admitted
runtime is available, run native execution once, then:

```text
simple spipe-docgen test/03_system/app/pkg/feature/package_manager_manual_spec.spl --output doc/06_spec --no-index
simple sspec-maintain scan test/03_system/app/pkg/feature/package_manager_manual_spec.spl
```

Inspect the generated manual for readable steps, folded implementation, correct
captures, zero stubs, and all seven maintenance scores. Retain executed case
counts and failures; loading or listing the source is not SSpec execution.

Missing work: qualified runner, dynamic evidence/captures, generated mirror,
authenticated registration/admission test provider, remote repository creation
authorization tests, and broader happy/edge/error case coverage. The authored
local registration and cold/warm Git fixtures are not execution receipts.
