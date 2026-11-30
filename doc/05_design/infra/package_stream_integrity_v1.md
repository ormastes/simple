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

The canonical streaming profile requires `metadata/package.sdn` first and
`metadata/integrity.sdn` second, both exactly equal to the canonical SDN encoder
output (no extra newline). The descriptor must match both plan and spool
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
