# Verified archive disk spool: source increment

Date: 2026-12-01, Asia/Seoul. State: source authored; runtime qualification
pending. Isolated branch `work/package-spool-20261201`, base `ae480b0c59e`.
This extends the artifact HTTP framing increment without changing the existing
buffered install path, archive format, registry authority or release policy.

## Interfaces and ownership

| Interface | Contract |
|---|---|
| `open_https_artifact_pull_v1(target, exact_length, maximum, deadline)` | Existing TLS owner plus reviewed `ArtifactHttpReadV1`; partial request writes and bounded response reads; no redirect or buffered fallback |
| `ArtifactHttpsPullV1.next_body()` | Nonempty binary chunk, actual complete EOF, or error; retains connection ownership until explicit close |
| `ArtifactHttpsPullV1.receipt()/close()` | Exact framing counts only; close consumes the handle once, and completed responses must still satisfy the network deadline |
| `create_package_archive_spool_v1(selection, storage, maximum)` | Explicit expected SHA-256/length, selected stable package parent, fresh private temporary directory and exclusive-created retained writer |
| `PackageArchiveSpoolV1.append(bytes)` | At most 1 MiB, never past signed length; writes actual bytes and updates pure incremental SHA-256 |
| `verify_finish()` | Exact stream length/hash, descriptor flush, consumed writer close, retained readonly reopen and bounded disk rehash before enabling reads |
| `read_at(offset,count)` | Verified phase only, at most 1 MiB and within exact archive bounds; retained-file identity checks before/after reads |
| `close()` | Consumes live file owners, deletes the fixed private file, then removes only the empty owned temporary directory; no recursion |
| `download_verified_registry_archive_spool_v1(plan, maximum, deadline)` | Reusable package entrypoint selecting central storage and signed location; checks current applicable policy/floor before transfer, after transfer and after disk verification |

TLS/framer, file and hash owners stay in one sequential loop. File/hash state
is not copied into a mutable callback capture. On errors, connection close is
attempted and the spool cleanup path runs. Failed filesystem cleanup returns
the retained stage location and an error; it never reports successful cleanup
or retries a consumed raw file handle. A verified spool remains a temporary
single-owner resource until the consumer calls close.

The central package storage facade selects the `artifact-spool-v1` schema and
`registry-archives` entry under the existing `simple-pkg` producer. It does not
create another root resolver. The file is `archive.part` beneath a unique
`.simple-package-spool-*` directory, not a public content-store entry.

## Trust and provider boundaries

The selected parent must be package-owned and stable against hostile ancestor
rename/replacement throughout the operation. This is the existing retained-file
precondition, not an ownership proof inferred from text or a storage receipt.
The factory validates absolute/local paths, rejects traversal, checks the final
parent/stage as real directories and checks that cleanup addresses a direct
owned child. It does not claim a new fully anchored hostile-parent capability.
Untrusted workspace/package metadata must not choose or weaken that parent.

Retained-file source supports Linux and Windows; unsupported host owners fail
closed and the created stage is cleaned or reported retained. Exclusive creation
does not claim all sharing is denied: the Windows retained owner denies write
and delete sharing while permitting read sharing. Writer closure and readonly
reopen therefore rely on the stated stable managed-parent contract. A second
disk hash is checked while retaining the final readonly handle, and later reads
check its identity. No hostile same-user actor or power-loss guarantee is added.

The network provider is the existing TLS-stream owner. Its availability and
large-transfer behavior are not established by this source increment. In
particular, no whole-body WinHTTP fallback is used. Endpoint query/redirect
support, retry/resume and pooled connections remain separate work.

An authenticated registry plan is a caller prerequisite; public plan/spool
structs are not proof of publisher authorization. The production entrypoint uses
the plan's signed location/digest/length and current known policy. The mechanism
does not create namespace/release admission or learn a new remote ban itself.

## Buffers, verification and next decoder boundary

The HTTP framer retains at most 16 KiB of headers, requests at most 8 KiB per
socket read, and returns only current chunks. File/hash append accepts at most
1 MiB. Disk rehash uses at most 64 KiB per read and fixed SHA state. No complete
compressed archive, tar tree or expanded payload array is constructed here.
The explicit artifact ceiling remains at most 1 TiB, with an explicit caller
budget; this is neither a measured supported package size nor a default.

The next incremental gzip reader can consume verified compressed windows through
`read_at`. It still needs bounded bit/window/CRC/ISIZE state. A streaming USTAR
reader then needs header/body/padding/terminator transitions and safe staging.
This increment does not bypass the current buffered decoder limits, activate
files, execute hooks, publish objects or claim large-package installation.

## Functional fixture and evidence

`test/diagnostic/package_archive_spool_probe.spl` requires an existing explicitly
trusted `SIMPLE_PACKAGE_SPOOL_FIXTURE_PARENT` and retained-file-capable execution.
It performs real disk writes/readback with every byte 0..255, verifies early-read
refusal and retained positional reads, and checks actual cleanup after valid,
digest-mismatch, short and oversized streams. Its oracle digest is
`40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880`,
independently calculated through the host .NET SHA-256 implementation. The
fixture payload is mechanism data, not a claimed installable package.

The fixture is authored, not executed in this lane. No giant/native build was
started during the active release session. Filesystem, TLS and end-to-end
runtime receipts are required before reporting this path qualified.
