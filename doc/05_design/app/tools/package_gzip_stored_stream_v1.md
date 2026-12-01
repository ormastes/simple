# Deterministic stored-block gzip stream, version 1

This explicit opt-in encoder writes standard gzip containing RFC 1951 stored
blocks. It does not compress payloads and does not replace the existing buffered
compressed defaults. The implementation is pure Simple; filesystem and sink
ownership remain with the caller.

`GzipStoredEncoderV1.create(limits)` validates input/output ceilings (up to 1 TiB
input and 2 TiB output) and a 1?8192 byte input-chunk ceiling. Call `start()` once,
write its returned ten-byte header exactly once, then call `update(chunk)` and
write each nonempty returned vector exactly once. Call `finish()` once and write
its final vector. Only then can `receipt()` return exact source/wire byte counts.
Sink errors abandon the private output; this codec does not authorize publication.
All format/limit failures are sticky. A finished encoder refuses further output.

The header has CM=8, FLG=0, MTIME=0, XFL=0 and OS=255. Every complete 32768-byte
payload block is emitted immediately as BFINAL=0 with a five-byte stored-block
header. Finalization emits a BFINAL=1 remainder, including an empty final block
when the payload length is an exact multiple of 32768, followed by IEEE CRC32
and ISIZE modulo 2^32. LEN/NLEN are little endian and complementary.

The encoder is single-owner and sequential; do not copy or concurrently mutate
its state. Caller chunk splitting cannot change the wire bytes. For input length `n`, exact
wire length is `n + 5 * (floor(n / 32768) + 1) + 18`. Updates preflight both source
and exact eventual finalization budgets before accepting input. At most one full
block is returned per update. Retained payload is smaller than 32768 bytes;
returned update vectors are at most 32773 bytes and finish vectors at most
32780 bytes. Caller-retained output history and runtime allocation reclamation
are outside these live-buffer bounds; total RSS is not measured by this design.

Authored regressions cover independent empty/abc vectors, all byte values,
32767/32768/32769/multiple-block boundaries, split determinism, buffered decoder
interoperability, lifecycle and quota refusal. The diagnostic emits actual encoder bytes as a hexadecimal wire record for
an independent test-only gzip decoder; filesystem providers are not in its closure. Authored tests are not an
execution receipt; source/task evidence must record actual commands and outcomes.

## Candidate execution evidence (2026-12-01)

The RC71 Windows P4 candidate source runner executed the typed `abc` diagnostic
and emitted `1f8b08000000000000ff010300fcff616263c241243503000000` (26 bytes).
Python's independent `gzip.decompress` returned exactly `b"abc"`, checking both
CRC32 and ISIZE. This is candidate diagnostic interoperability, not release
admission, throughput or total RSS qualification. The six broader SSpec examples
remain authored unless a separate execution receipt states otherwise.

The older candidate initially exposed the already-recorded scalar `merge`
rewrite defect. Counter assignments document its operand-order compatibility
form. A fuller inferred-class diagnostic then lost its method owner; the minimal
typed variant succeeded. Type annotation and IO-closure reduction were changed
together, so the precise cause is not isolated; see the producer-specific record. A zero CLI exit without the
expected wire record was deliberately rejected as evidence.

The bounded 32768-byte all-byte-pattern diagnostic also executed successfully
with caller chunks of 4096 and 8192 bytes. Independent Python gzip decompression
recovered exactly `bytes(range(256)) * 128` from both emitted 32796-byte vectors;
the vectors were byte-identical. The oracle checked nonfinal LEN=32768,
NLEN=32767, the final empty block, CRC32 and ISIZE=32768. Wire SHA256:
`7dea53e5b8f08339e15f090e998c6de0e3bbf3a0a582895c0b656a1235c04b3c`.
Captured candidate output is `build/test-artifacts/gzip-stored-encoder/boundary.log`
in the isolated encoder worktree. This is not a throughput or RSS measurement.
