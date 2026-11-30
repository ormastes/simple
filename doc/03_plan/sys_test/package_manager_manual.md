# Package manager installation and registration manual tests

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
| REQ-PKG-MANUAL-002 | Submit authorized registration and retain request identity | Run real `pkg register` against explicit controlled registry and repository | Acceptance gate fails without fixtures; current production CLI lacks registration |
| REQ-PKG-MANUAL-003 | Install actual payload, fail without fabricated success | Production `do_install`, read installed file/lock; unsupported registry refusal | Local development path installs only; no authenticated archive claim |

Run on a qualified self-hosted runtime with Git installed. Production installation
currently invokes shell link/copy helpers, so cross-platform success must be
measured rather than inferred. Fixtures use unique directories under the owned
artifact root and remain for diagnosis; no global cache or user directory is
deleted. Git fixture commits disable signing and override author identity only
for that invocation. They never alter user Git configuration.

Supply `SIMPLE_PKG_MANUAL_CLIENT` only after independently admitting its binary
identity and lineage. `SIMPLE_PKG_MANUAL_PUBLISHER_REPOSITORY` and
`SIMPLE_PKG_MANUAL_REGISTRY_PATH` must designate disposable controlled resources.
Do not pass ambient live registry/GitHub mutation access. A zero registration
exit plus printed request does not prove admission or installability; future
registry integration must additionally assert an independently read accepted
record and verified published snapshot. The current scenario proves submission
only when the real command exists and executes.

Execution order: repository fixture; local install; controlled registration;
unsupported-registry refusal. Scenarios are independent and do not share state.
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
registration implementation and trusted admission test provider, remote
repository creation authorization tests, exact Git cold-lock scenarios owned by
the package correctness lane, and broader happy/edge/error case coverage.
