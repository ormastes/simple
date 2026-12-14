# File text codec sessions cost ~32 us/byte under the interpreter, ~3.3 GB RSS under JIT

- Status: fixed by `901fe495f49` (2026-10-19, "perf(codec): bulk UTF-8 validate/decode for file text I/O"); re-audited 2026-12-11 on `origin/release/1.0.0` — see "Resolution" below. (Original owner = text-codec chain 153c3df094e / d0f24c53365 / 8a17d0ee7c3.)
- Found: 2026-10-19 while fixing `seed_interpreter_text_codec_file_io_empty` (interpreter byte-array contract)

## Measurement

Bench: write a 1 MiB text with `std.io_runtime.file_write` 5x, then `file_read` it 5x.
Seed built from this lane (sha256 f49a027986fb...), `MemoryMax=6G` scope.

| stdlib | mode | write x5 | read x5 | max RSS |
|---|---|---|---|---|
| pre-codec `31e45c70df3` | interpreter | 2 ms | 1 ms | 82 MB |
| pre-codec `31e45c70df3` | jit | 2 ms | 1 ms | 167 MB |
| codec (`387af110552` + fix) | interpreter | 166 s | 169 s | 243 MB |
| codec (`387af110552`) | jit | 1.7-2.3 s | 2.7-3.2 s | 3.36 GB |

Scaling is linear (64 KiB: 2.0 s, 256 KiB: 8.3 s, 1 MiB: 33 s per op): it is
per-byte interpretation, not quadratic copying.

## Cause

`src/lib/nogc_sync_mut/io/file_text_session.spl` and the external-text codec
(`src/lib/common/encoding/external_text.spl`, `io/external_text_io.spl`) move and
validate every byte in Simple loops (`for byte in chunk: bytes.push(byte)`,
grow-by-copy, per-byte UTF-8 validation), where the pre-codec path made one
runtime call (`rt_file_write_text` / `rt_file_read_text`).

## Fix direction

For the UTF-8 / `BomPolicy.Preserve` default codec, validate and convert through
bulk runtime owners (`rt_text_validate_utf8`, `rt_text_to_bytes`,
`rt_bytes_to_text`, bulk byte concat) and keep the per-byte path only for
UTF-16 and BOM handling. Strictness must be unchanged.

## Resolution (re-audited 2026-12-11)

The fix direction above landed in `901fe495f49` (an ancestor of
`origin/release/1.0.0` at `0252adc39cb`) and is still present in current source:

- `text_bytes.spl`: `utf8_bytes_valid` (`rt_utf8_validate`) and
  `text_bytes_concat_checked` (`rt_array_concat`) are bulk dual-lane owners.
- `host_text_boundary_v1.spl` `host_validate_text_span_v1`: a whole unprefixed
  UTF-8 span is accepted in one call; only a rejection re-runs the scalar loop,
  so error code / byte offset / precedence are unchanged.
- `external_text.spl` `external_text_decode`: valid `Preserve` UTF-8 decodes via
  `utf8_bytes_valid` + `bytes_to_text` with no owned copy;
  `external_encode_internal` extracts with `rt_text_to_bytes` and validates in bulk.
- `file_text_session.spl`: `file_session_read_bounded_fd` and `read_at` append
  each chunk with `text_bytes_concat_checked`; read requests grow with the held
  bytes so appends stay linear.

Measured in `901fe495f49` (5 writes + 5 reads of 983040 bytes, seed f49a0279):
interpreter 166/169 s -> 3 ms / 13-26 ms, 107 MB RSS; JIT OOM at a 2 GiB cap
(3.36 GB in this record) -> 21 ms / 1184 ms, 522 MB. Regression spec:
`test/01_unit/lib/encoding/utf8_bulk_validation_spec.spl`.

Remaining per-byte paths, all outside the default UTF-8 `Preserve` case or
tracked elsewhere:
- line mode (`file_session_read_line_fd`): reads 1 byte per syscall by design;
- `BomPolicy.Require` encode, UTF-16, and invalid-input error paths;
- the pure-HIR interpreter fallbacks inside `text_bytes.spl`;
- JIT reads that remain ~300x slower than pre-codec: the seed hybrid-JIT splice
  returns `[u8]` with boxed elements, so `rt_utf8_validate` refuses them and
  decoding falls back to the per-byte copy. Tracked in
  `seed_hybrid_jit_spliced_u8_array_boxed_elements_2026_10_19.md`.

Re-verification attempt 2026-12-11 (Windows): a native-built 1 MiB x5
write/read benchmark using the rc.76 bootstrap compiler did not link.
`native-build` failed after 21 min with `E-UNIT-TLDR-PROVIDER-METADATA: required
provider HIR unavailable ... external_text.spl`, which is a native-build
provider-cache failure, not a codec result. No new runtime number was produced
on this host. The closure rests on the source audit above and the measurements
from `901fe495f49`.
