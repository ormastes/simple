# Create, register, and install a Simple package

**Evidence status: AUTHORED_UNRUN.** This is an authored manual companion to
[the executable SSpec](../../../../../../test/03_system/app/pkg/feature/package_manager_manual_spec.spl),
not generated output or proof of a passing install. A qualified Simple runtime
was unavailable; execution, capture, generation, and maintenance review are
pending. One candidate-only `spipe-docgen --help` diagnostic expanded a
2,069-file closure and was stopped after more than 34 seconds without help or
generation. This is a startup defect, not a passing or failing spec result.

## Create a publisher repository

Create a directory containing `package.sdn` and the actual sources under `src/`.
For example, declare `name: manual-greeting` and `version: 1.0.0`. Initialize Git,
add the declared files, and commit them. The executable scenario uses an isolated
local repository and checks the committed source with `git show`; it never
creates a public GitHub repository during a test.

For a real publisher, create the remote repository through GitHub or an
authorized `gh repo create <owner>/<repository>` invocation, then push the exact
source commit. Remote creation is a separate provider operation and remains
outside this local fixture's coverage. The registry repository
`ormastes/simple_registry` is distinct from each publisher's source repository.

## Register a package

The target workflow is `simple pkg register --repository <repository-url>`.
Registration binds an authenticated publisher and stable repository identity to
an authorized namespace; opening a pull request alone is insufficient proof.
Retain the returned request ID and submission state. A submitted request is not
accepted publication and does not make bytes installable.

**Current limitation:** `pkg register` is not implemented in the inspected CLI.
The executable acceptance scenario fails explicitly without a qualified client
and controlled repository/registry fixture. Even with those settings, it cannot
pass until an independent authoritative registration-record check is implemented;
printed submission tokens are insufficient. It does not claim registration
succeeded. No live endpoint or signing authority is implied by
the development `registry/` submodule.

## Install a package

The currently covered working path is a local development dependency. In the
consumer's `package.sdn`, add:

```sdn
name: manual-consumer
version: 0.1.0
dependencies:
    manual-greeting:
        path: "/absolute/path/to/publisher"
```

Run `simple pkg install` from the consumer. The scenario invokes the production
installer, requires status zero, reads
`packages/manual-greeting/src/greeting.spl`, compares its complete contents to
the declared publisher payload, and checks `package.lock.sdn` exists. A created
directory or printed success alone is insufficient.

A development path dependency remains mutable source. This scenario does not
prove registry authentication, archive verification, durable cache-independent
generations, or a frozen Git replay.

<details>
<summary>Failure behavior and executable details</summary>

The additional scenario supplies an unsupported registry dependency, requires
nonzero installation status, and verifies no placeholder source or successful
lock appears. When a real registry provider is implemented, this scenario must
use an explicitly unconfigured provider rather than assume every registry
dependency is unsupported.

The executable source contains implemented fixture helpers, production calls,
manual `step(...)` labels, and explicit exec capture annotations. Fixture and
future capture artifacts belong under
`build/test-artifacts/03_system/app/pkg/feature/package_manager_manual/`.
No captures have been produced yet. The mirrored generated executable block
will be supplied by `spipe-docgen` after qualified execution becomes available.

</details>

See [the test plan](../../../../../03_plan/sys_test/package_manager_manual.md)
for traceability, fixture settings, execution commands, and remaining gates.
