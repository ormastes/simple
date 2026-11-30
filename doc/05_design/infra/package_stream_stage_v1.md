# Streaming provisional package extraction

Status: source-authored; native/runtime qualification pending. This slice does
not activate or publish a package and does not change the existing buffered
CLI/offline installation route.

`stage_registry_archive_spool_v1(plan, spool, host, limits, maximum_entry,
owned_parent)` composes the verified disk spool, incremental gzip/USTAR reader,
shared canonical metadata/integrity consumer, and real provisional file writer.
The plan must come from the authenticated registry planner. Public structs and
raw mechanism receipts are not authorization. The parent and ancestors must be
package-owned, private and stable against hostile replacement for the complete
operation, as required by the existing retained-file owner. This is an explicit
caller contract, not a claim that a path/receipt establishes filesystem authority.

Before each write, the integrity consumer accepts the event and applies the
shared host-path rules. The sink independently uses the same incremental path
set, rejects special permission bits and invalid lengths, creates/checks fresh
private directories componentwise, and opens each output exclusively through the
existing retained-file provider. Only one output/readback handle is retained at
a time. Data chunks are at most8192bytes and cannot exceed the declared length.
All payload files remain provisionally created with the retained-file provider's
safe initial mode. Requested permissions are deferred until full stream success.

Every entry is synced, closed, reopened through a retained handle, and rehashed
from disk in8192byte windows against the written entry bytes. The outer integrity
consumer separately compares payload hashes to the canonical integrity table.
The wrapper rehashes the exact compressed bytes consumed from the spool, requires
validated gzip/USTAR EOF and complete integrity coverage, rechecks policy/floor,
applies/records safe requested modes, and rechecks policy/floor again before
returning the existing `StagedPackageArchive`. The consumed spool is closed and
removed on both outcomes. No whole production payload array is allocated.

On failure all retained file handles are closed; the private incomplete stage is
retained with its exact diagnostic path. It is never returned as successful or
activated. There is no recursive error cleanup, execution or fallback to buffered
HTTP. A caller must preserve the private stage isolation while diagnosing or
removing it. Cleanup failure is an error even after content verification.

`download_stage_large_registry_archive_v1` is an explicit opt-in HTTPS provider
seam for artifacts larger than the16MiB buffered profile, within explicit caller
budgets. It downloads via the verified streaming spool and invokes the same
stage. Existing routes retain compatibility; no advertised CLI large-install
capability or automatic cutover is added. It supports only the existing canonical
regular-file USTAR + single gzip profile; no PAX, links or special files. Retained
file support is currently Linux/Windows; other host providers fail closed.
Existing TLS/retained/mode provider support still requires real target evidence.

Focused real filesystem fixture:
`test/diagnostic/package_archive_stream_stage_probe.spl` requires the explicitly
trusted `SIMPLE_PACKAGE_SPOOL_FIXTURE_PARENT`. It constructs a bounded fixture,
streams it through an actual verified disk spool in fragments, composes codec,
integrity and staging, checks32769all-byte-pattern payload bytes, empty-file and
executable-mode/size receipts, and asserts traversal, overrun and special-mode
refusal with handle closure. Fixture wire/payload arrays are test generators,
not production implementation. The fixture is authored and has not executed.
An earlier native spool qualification stopped at missing retained-private-credential
native link symbols. The parent subsequently verified the spool disk fixture
with its required runtime owner; canonical runtime-list integration is separate.
That spool evidence does not qualify this new extraction fixture.

Remaining integration: qualify exact native/provider closure, execute the disk
fixture and failure cases, then connect an explicit user-selected large-package
route to normal generation preparation/activation with current policy checks.
This stage deliberately leaves that activation authority unchanged.
