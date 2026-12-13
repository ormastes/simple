# Typed LZMA range carry

Run `bin/simple test test/01_unit/lib/common/compress/typed/lzma2_typed_carry_spec.spl --mode=interpreter`.

The four examples compare exact encoded bytes and decoded bits. Two 32-bit
sequences force a carry into the emitted prefix, including one through a
trailing 0xff. Another 32-bit sequence and the historical eight-bit mixed
sequence check unchanged streams.

The reference calculation keeps an arbitrary-precision lower bound, scales it
by 256 at each normalization, and serializes it in big-endian order with
four initial bytes, one byte per normalization, and the typed trailing pad.
