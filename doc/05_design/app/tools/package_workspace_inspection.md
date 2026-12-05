# Workspace package list and verify

`simple pkg list [--dev] [--json]` and `simple pkg verify [--dev] [--json]`
observe the current directory only. Prefer `package.sdn` with `packages/`;
otherwise use `simple.sdn` with `simple_modules/`. Both use `package.lock.sdn`.
The legacy `simple.lock` belongs to another schema and is never consumed.

Read the selected regular, no-follow manifest once (1 MiB cap), then the regular,
no-follow package lock once (4 MiB cap). Parse install inputs and require schema2
exact manifest-byte and dev-selection binding. Reports distinguish missing,
unbound legacy and stale locks. Enumerate only declared aliases, production by
default, with explicit `--dev` adding dev aliases. Reject ambiguous aliases.
Never infer installation from the presence of a lock or scan the cache/store.

Each row carries source, version, observation status and proof scope. Git views
must match the locked full commit and source binding, and have a clean local Git
status including ignored/untracked files. Refuse assume-unchanged/skip-worktree
flags. POSIX views must be links; Windows Git views must be independent real
directories. Path views must retain the requested and locked resolved target
identity; they remain mutable, with no content-pin assertion. Local Git probes
use no network, optional index locks are disabled, and inspection writes nothing.

Git status is a working-tree observation relying on Git's stat cache, not a
cryptographic rehash of every file. The output says
`exact_commit_source_and_git_status_not_payload_rehash`; a successful workspace
verify means those stated identity/cleanliness checks, never adversarial byte
integrity. A hostile concurrent workspace mutation is outside this observational
contract. Existing origin compatibility helper performs a local Git config read.

SDN is default, JSON explicit. List reports unavailable states without presenting
them as installed. Verify returns nonzero for any missing/stale/unsupported,
dirty, unknown or mismatched observation, including an unbound empty selection.
Invalid options and parse/read failures return nonzero for both commands.

## Managed registry scope

Explicit managed-registry verification is a separate integration: it must bind
the active leaf/graph receipt to expected registry/package/variant and verify
payload bytes through receipt-bound member SHA-256 or the exact trusted archive.
An archive digest in a pointer alone does not prove installed bytes; an unsealed
integrity table and payload can be changed together. Do not claim current signed
policy freshness from a historical policy revision. Read-only root resolution
must not call store creation/producer registration. This workspace owner rejects
managed options rather than pretending workspace observations implement them.

## Evidence

`test/01_unit/app/pkg/workspace_inspect_spec.spl` covers explicit dev selection,
missing/legacy/matching/edited locks, refusal of unproved views and truthful output
scope. These tests are authored, not execution evidence. Native POSIX/Windows
view integration and compiler checks remain required before qualification.
