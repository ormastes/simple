# Retained local publication preflight

This extends only local consistency validation. It cannot authenticate a
publisher, admit a release, upload bytes, extract payloads or activate packages.
Existing dry-run and prepared-data-only output/status contracts remain intact.

The CLI retains the existing <=16 MiB buffered path and its 64 MiB expansion
cap. A size observation above that threshold selects the retained-file path,
with the existing online archive ceilings: 512 MiB compressed, 1 GiB expanded,
and 8194 members. The size observation is a route hint only. Both paths enforce
actual no-follow regular-file reads and their own byte limits; neither falls
back after refusal. A file growing after a small hint is refused by the small
reader instead of causing an unbounded read or implicit route retry.

`validate_package_publish_path_stream(path, sidecar_bytes, identity, limits)`
strictly validates one bounded immutable sidecar byte snapshot, using the exact
release sidecar field binder and strict limits. Canonical SDN (optionally one
terminal newline) is mandatory. Buffered and streaming preflight share this
single-parse owner, unique digest/length selection and dependency comparison.

The streaming entrypoint opens one fresh retained file. A bounded sequential
SHA256 pass reaches real EOF and checks retained identity/size/revision and the
logical cursor. Only then can exactly one canonical sidecar candidate match the
actual digest and length. A second pass uses positional reads on that same
retained file, hashing consumed compressed bytes again while driving
`PackageArchiveStream` and `PackageIntegrityStreamV1`. Both passes use <=8192
byte reads. No pathname reopen occurs between passes. The wrapper closes the
retained handle on success and every typed error, treating close failure as a
failure rather than returning a validated report.

The existing stream consumers enforce gzip CRC/ISIZE and EOF, USTAR bounds and
termination, canonical bounded descriptor/integrity metadata, exact descriptor
identity/variant/target, path collision rules and every listed payload hash.
Only the first descriptor (<=64 KiB) is additionally retained for comparing its
typed dependency list with the already validated sidecar. Final success requires
full stream completion, exact second-pass archive SHA/length and unchanged
retained file metadata. No payload body survives in the report.

The result remains `LocalValidatedOnly`. Files may change after close; a future
uploader must stream and check the recorded bytes again. Prepared submissions
already recheck the second sidecar read against the preflight digest and length.
This work does not add remote publication or weaken those checks.

Retained-file support currently covers Windows and Linux. Unsupported owners
refuse large preflight; small path behavior remains unchanged. Stable ancestor
and regular-file owner assumptions are inherited from RetainedFile, not inferred
from an arbitrary receipt or path spelling. Logical chunk bounds are not an RSS
benchmark or proof of runtime allocation reclamation.

Authored cases compare real small-file buffered/streamed reports, produce a
17 MiB payload directly to disk with the existing streaming package writer,
exercise the actual CLI selection, reject rebound malformed gzip, payload hash
failure, target mismatch, ambiguous archive bindings and dependency mismatch.
A Linux-only retained-handle mutation case covers revision drift. The native
Windows CLI built from `8e665a01fdc` prepared a request from a 17,833,143-byte
archive produced by the streaming packer. The broader SSpec and Linux mutation
cases still require runtime evidence.

Real pack compatibility: descriptors emitted by `pack_package_archive` contain
one terminal LF. The new positive fixtures include those exact bytes, and one
case calls the actual pack API before retained preflight. Integration depends on
the shared `archive_stream_integrity` owner accepting canonical bytes or exactly
canonical bytes plus one LF (owned by the parent lane); this lane does not alter
that shared validator.
