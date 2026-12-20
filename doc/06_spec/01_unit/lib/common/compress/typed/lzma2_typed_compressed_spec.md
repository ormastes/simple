# Typed raw LZMA2 chunks

Run `bin/simple test test/01_unit/lib/common/compress/typed/lzma2_typed_compressed_spec.spl --mode=interpreter`.

The examples decode an independent raw LZMA2 stream, compress and restore a
non-periodic sample, verify stored fallback for one byte, and reject missing
or trailing terminator data. The reference fixture uses the first 192 bytes
of the repository's text corpus. Generate it from the repository root.

```sh
head -c192 test/fixtures/compress/zstd/text.raw | xz --format=raw --lzma2 -c >test/fixtures/compress/lzma2/text192.lzma2
```
