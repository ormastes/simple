# Typed LZMA2 chunk size boundary

Run `bin/simple test test/01_unit/lib/common/compress/typed/lzma2_typed_chunk_size_spec.spl --mode=interpreter`.

Each example passes 65,537 bytes through the typed encoder and decoder.
Both a single-byte run and a two-byte pattern must use a 65,536-byte stored
chunk followed by a one-byte continuation and the stream terminator.
The decoded bytes must match the entire input.
