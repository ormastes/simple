# Verified spool to streamed package integrity

Status: source-authored integration, runtime qualification pending. No package
activation, publication or payload staging is implemented by this slice.

`verify_registry_archive_spool_v1(plan, spool, limits, maximum_entry)` consumes
and closes a retained verified spool on success or failure. The plan must come
from the authenticated registry planner; public models and returned receipts
are not independent authority. The spool retains its documented trusted stable
package-owned parent requirement and existing host-provider limitations.

The wrapper checks live policy/floor before and after processing, binds the
spool's exact sidecar/archive digest and length to the plan, then reads at most
8192 compressed bytes at a time. It rehashes the compressed bytes actually
consumed, drains the incremental gzip/USTAR decoder, and requires its validated
EOF receipt. No whole compressed archive, expanded archive or payload member
array is allocated. Descriptor bytes are capped at 65536; integrity bytes at
4194304; payload count at8192. Only metadata, empty-data path records and bounded
hash/destination inventories survive between decoder events.

New canonical regular-file package writers require `metadata/package.sdn` first
and `metadata/integrity.sdn` second, both nonempty and mode 0644. Subsequent
payload members use strictly increasing canonical SDN path order and cannot
occupy the reserved metadata directory. Buffered and streaming packing share
one member-layout owner and its byte/count limits. Established v1 readers keep
their prior regular-file compatibility, including historical descriptor modes,
payload order and ordinary files in the metadata directory, while retaining
their original digest, metadata, path and budget validation. Structural
inspection alone does not establish integrity. Streamed metadata must equal
the canonical SDN encoder output, allowing exactly one terminal LF. The descriptor must match both plan and spool
identity/variant. The integrity schema has exactly `schema` and `files` keys,
valid lowercase SHA-256 strings and exact coverage of every payload entry.
Each regular-file member hashes incrementally; truncation, surplus data,
digest mismatch and missing/unlisted entries refuse success. Existing strict
USTAR profile rules still apply; this does not add PAX, links or special files.

`PackageArchivePathSetV1` factors the existing complete-set host-path validation
into one incremental owner shared by buffered and streaming callers. It checks
each path and its ancestors once rather than rescanning all prior members.
The existing buffered function delegates to this owner with the same error
messages. A stream failure poisons its consumer; no partial receipt is success.

`PackageIntegrityStreamV1` is a provisional event consumer useful to a future
secure staging owner. Its direct event/receipt API does not establish gzip EOF,
archive authenticity, policy, or admission by itself; the spool wrapper supplies
those checks. Before payload writes, a future staging owner must retain rooted
exclusive destination handles under a qualified stable parent, accept validated
Start events, write Data provisionally, verify all entry hashes and final EOF,
recheck policy, close/sync all handles, and only then publish a complete stage.
This slice deliberately exposes no provisional payload bytes or write callback.

Focused executable fixture:
`test/diagnostic/package_archive_stream_integrity_probe.spl`. It exercises a real
fragmented gzip/USTAR all-byte roundtrip, digest/truncation/coverage/order/path/
metadata-cap/canonicality/identity refusals and buffered/incremental path error
parity. It has not been executed in this lane; no native build was started.

The focused `test/01_unit/app/pkg/archive_stream_spec.spl` scenarios pack real
gzip/USTAR bytes and verify them through both bounded integrity readers. They
also verify established v1 layouts constructed through the low-level tar and
gzip owners, and refusal to create new archives with noncanonical descriptor
mode or reserved metadata payload. The generated acceptance manual is under
`doc/06_spec/01_unit/app/pkg/archive_stream_spec.md`. These new executable
scenarios remain pending an admitted FullCLI; they do not qualify PAX,
additional gzip profiles, transport resume or live registry installation.

## Explicit bounded optional gzip headers

The default constructor continues to require FLG=0; no v1 installation or
integrity policy is widened. A structural inspection caller may explicitly
choose PackageArchiveStream.create_with_optional_headers(limits,
max_entry_bytes, max_header_bytes) and a header cap of 11 to 1024 bytes.
The exact cap includes the ten fixed bytes, FEXTRA length/data, zero-terminated
FNAME/FCOMMENT and FHCRC. Ten bytes selects the canonical strict profile.
Optional fields are ignored as metadata, never interpreted as destination
paths. The shared gzip header parser verifies FHCRC independently of payload
CRC/ISIZE; a missing field or unterminated string cannot scan beyond the
selected cap. Compressed/expanded/member limits and EOF remain mandatory.
This is an opt-in structural interoperability capability, not admission for
a broader package format or a substitute for trusted expected archive SHA-256.

The focused acceptance spec is
test/01_unit/app/pkg/archive_optional_gzip_header_spec.spl. Its independent
zlib wire fixture includes all optional flags and a valid header checksum.
The Python standard-library gzip oracle decoded that fixture as abc;
the actual Simple SSpec remains AUTHORED_UNRUN pending the admitted FullCLI.
Run it with --mode=interpreter --assert-ran, along with the existing
archive_stream_spec.spl and gzip_package_stream_v1_spec.spl.
PAX, new admission policies, pooled HTTP and durable resume remain separate.

### Local PAX metadata inspection (explicit future profile)

`std.common.archive.pax_local::pax_local_metadata_v1` inspects one bounded
local PAX payload, accepting unique ASCII relative `path` and decimal `size`
records. It checks exact byte-prefixed record lengths, termination, duplicate
keys, the 4 KiB metadata ceiling, and a caller's future regular-member size
budget before returning optional typed fields. Unknown keys and ambiguous
record encodings are rejected. This component is read-only and does not alter
canonical USTAR parsing, archive activation, or host destination policy. Full
PAX framing, following-member binding, resolved path collision checks, UTF-8,
and native interoperability qualification remain separate implementation gates.

Run `test/01_unit/app/pkg/archive_local_pax_spec.spl --mode=interpreter --assert-ran`
with an admitted FullCLI. The authored scenarios require exact limits, optional
fields, and malformed/ambiguous record refusal; no runtime PASS is claimed.


### Explicit bounded local PAX framing

`UstarStreamReader.create_with_local_pax` opts into one checksum-validated
local `x` envelope followed immediately by one regular member. The reader
retains at most the selected metadata cap (1?4096 bytes), verifies its zero
padding, parses the existing typed local metadata, and uses the selected path
and size for the following member's regular events and byte accounting. Local
metadata emits no Start/Data/End events and is not counted as a package file.
Duplicate detection is on the resolved regular path, not the envelope name.
Consecutive metadata and missing following headers refuse; global and other
entry types remain unsupported. The regular raw header must independently pass
canonical USTAR validation, even when a field has an override. The archive
budget includes metadata header, payload and padding, and all regular entries.

`PackageArchiveStream.create_with_local_pax(limits, max_entry_bytes,
max_pax_bytes)` composes the same profile with canonical gzip, explicitly
for structural inspection. The default constructors and installed-package
integrity paths remain strict USTAR only; this is not filesystem authority.
UTF-8 metadata, broader PAX keys, package-profile admission and native
interoperability qualification remain separate gates.

Focused acceptance: `test/01_unit/app/pkg/archive_local_pax_framing_spec.spl`
with `--mode=interpreter --assert-ran` on an admitted FullCLI. Independent
Python tarfile validates the fixed local header checksum and selected regular
path, size and binary data; actual Simple execution remains AUTHORED_UNRUN.
