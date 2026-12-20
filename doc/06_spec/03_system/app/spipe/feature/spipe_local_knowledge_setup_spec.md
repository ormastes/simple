# SPipe local knowledge setup

The next compatibility revision extends the installed common/organization/project
layout with distinct company, user, and host knowledge scopes. Each
knowledge-owning scope exposes a root index and lazily created `raw`, `wiki`,
`doc`, and `skills` surfaces with their own indexes when present.
Research composes authorized scopes deterministically and treats
`runtime/<user>/<host>/cache` as reconstructible while retaining `state` history
and resumable runs and protecting live `run` files. The executable scenarios
for these additions remain planned; this manual does not claim they pass yet.

**Executable evidence:**
`test/03_system/app/spipe/feature/spipe_local_knowledge_setup_contract_test.shs`

## Create a personal SPipe repository

The user initializer creates an outer user-owned `.spipe` Git repository and
an inner `.spipe` common gitlink in the existing compatibility mode.
The December 8 selected deployment uses canonical `~/spipe`, a private `~/.spipe` workspace
with a common link, and Simple's `.spipe/common` route to that checkout. Company,
department, project, user, host, and account-specific mount paths have separate
owners. This target remains planned until integrated execution evidence exists.

## Connect common knowledge

The common checkout is pinned by Git. Running setup again preserves its commit
and does not duplicate scope registrations.

## Set up a cloned project

The project bootstrap initializes the common revision already recorded by the
clone and registers the exact checkout in machine-local configuration. It also
recognizes the legacy `.spipe/spipe` layout without moving dirty state.
The Simple wrapper honors recorded project Gitlinks before unpinned home routes; canonical home common is `~/spipe`, reached through `~/.spipe/common`. Existing reversed layouts stay in place; the shared locator remains planned. Existing revision requirements
must match the selected checkout or yield an explicit incompatibility result.

## Update owner-approved knowledge

Authors choose common, company, organization, project, user, or host ownership,
update the smallest
canonical artifact, and refresh dependent indexes. Rebalancing and common
publication remain reviewed proposal operations.

## Planned workspace acceptance

Plan-only setup performs no writes or network calls. Repeated setup preserves
authored preferences and pins; project registration leaves its source tree
unchanged. Authorized research enters indexes and selected leaves, then follows
normative/evidence references. Cache refresh preserves retained run history.
Company membership does not disclose sibling-department knowledge. Migration
requires reviewed ownership, content hashes and recoverable operations.

The separately supplied Node package's reported 25 fixture tests are research
input, not evidence for the executable path above. CLI/MCP schema-2 integration,
native-platform behavior, shared locator parity, and migration recovery remain
acceptance work recorded in the companion system-test plan.

## September 29 home routing evidence

Run `sh test/03_system/app/spipe/feature/spipe_home_routes_contract_test.shs`.
The historical September 29 shell fixture passed on Linux for the old reversed defaults: home routes resolved through
`~/spipe/common`, repeated setup preserves routes, conflicting private content
remains unchanged, explicit roots with spaces work, and identical roots fail.
The fixture uses a minimal core delegate to isolate the Simple wrapper contract;
it does not establish SPipe core installation or scope registration correctness.
The PowerShell counterpart requires native Windows verification.

## December 9 corrected wrapper routing evidence

The isolated Linux shell fixture now targets canonical `~/spipe` and
`~/.spipe/common`. It checks canonical routes, repeatability, conflicting
content, explicit paths with spaces, same-root rejection, existing reversed
layout compatibility, explicit invalid selection, recorded project pin
precedence, private-root separation/expansion including filesystem-root rejection, explicit-vs-implicit reversed pinned workspace selection, preservation of dirty and ignored content, and malformed/nested package identity rejection. Additional
placeholder, symlink and migration-guard cases remain separate scenarios.
The wrapper uses a minimal delegate and local Git repos, not an actual
upstream SPipe installation. No native Windows run is claimed.

Actual Linux exit-0 receipts: 17 full-route scenarios, two explicit home
placeholder scenarios, one symlink scenario and four migration-guard
scenarios (24 scenario observations in total). Full-route log SHA-256
`3c4c04143f207c2e1e9ee071147304c386127bca9b7c4fb9e278848e5c97f579`;
placeholder/symlink/migration log SHA-256:
`29dd3692dbc36453d2d9ea443b92fa2569f7e41aec91386ca078f003504bf60a`,
`803820ed8f831307123a2ca1a04f9e0292990c3685b413214997cc436615d533`,
`6e9f8df32c9730b1f9f9bc4c4263d01dedfa63de5229eddb57703951b4410b78`.
The shell wrapper SHA-256 is
`c3bd01d30703cb86f621e390f6594ed64ffadf922f5eb81bd183aec916d10855`;
the fixture SHA-256 is
`9877a603ace23e11375b2056a114dd720b74d31bb087ae623e36352d78d5b762`.
PowerShell changes are source-reviewed only; pwsh was unavailable on
this host. No live home directory or repository submodule was modified.
