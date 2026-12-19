# seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27

- Bug ID: `seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27`
- Status: CLOSED
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27.sdn](db/seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27.sdn)
- Source: [src/compiler_rust/runtime/src/value/collections.rs](../../../src/compiler_rust/runtime/src/value/collections.rs) and [src/compiler_rust/compiler/tests/seed_jit_u8_into_word_array_reader.rs](../../../src/compiler_rust/compiler/tests/seed_jit_u8_into_word_array_reader.rs).

## Summary

Under the Rust seed JIT, a byte-packed `[u8]` array reaching a `[i64]`/`[u64]`/`[u32]` parameter previously indexed 8-byte word slots directly (reading `0` at index 1 of `[1u8, 255u8, 128u8]`). Direct typed `[u8] -> [i64]` calls are now statically rejected with `E1003` at HIR lowering, untyped-relay word readers and hoisted loop readers decode byte-packed `[u8]` elements accurately in the Rust runtime, C runtime, and Cranelift JIT inliners, and word writers trap cleanly on byte-packed arrays.

## Verification 2026-12-19 (`L2-rust-seed-verify`)

- **Status:** `CLOSED` (`fixed` on `release/1.0.0` HEAD `5e148303bae56e4b7d2a67a10274367f72cb6ee9`, host `linux_aarch64_thor`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test seed_jit_u8_into_word_array_reader`: `4 passed; 0 failed` (`sha256:c82f4b90c429ce5c55dc62c1486ce36eee3927725cba0d3d99c5798296e12cb0`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib test_typed_words -- --test-threads=1`: `10 passed; 0 failed` (`sha256:f9c7f81b7d6a7a512769a02959cfd0f5b66d974599919eacdd4441d5502fb047`).
- `SIMPLE_LIB=src SIMPLE_U8_RESID_SEED_BIN=/home/yoon/dev/simple/bin/local/simple /home/yoon/dev/simple/bin/local/simple test test/01_unit/compiler/seed_u8_word_array_residual_shapes_spec.spl --mode=interpreter`: `6/6 PASS` (`sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`).
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/01_unit/lib/nogc_sync_mut/websocket/ws_accept_raw_digest_base64_spec.spl --mode=interpreter`: `5/5 PASS`.
- `SIMPLE_LIB=src /home/yoon/dev/simple/bin/local/simple test test/02_integration/app/scv_allocation_bounds_spec.spl --mode=interpreter`: `4/4 PASS`.
- Evidence report: [doc/08_tracking/evidence/rel100_noboot_2026-12-19_L2.md](../evidence/rel100_noboot_2026-12-19_L2.md).
