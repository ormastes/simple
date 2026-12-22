# Seed LLVM native: a narrowing integer cast keeps the high bits

Status: closed

Found 2026-12-22. P1, fixed in d686c39cbb0, waiting for a landed-seed run.

`300 as u8` was 300, `200 as i8` was 200 and `4294967295 as i32` was 4294967295.
The interpreter, JIT and Cranelift give 44, -56 and -1. `compile_cast` returned
the source value unchanged for integer to integer.

Test: `llvm_int_narrowing_cast_drops_the_high_bits`, 26 wrong values before, ok after.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 14, `source_sha=14a0779ff03637ff2035c2c3212c0b8dfc312107`, `--features llvm` seed SHA-256 `45c320ffa853a405de429dcfae75ad2dcb1133148f9efab31dd024041a28a91d`, fix commit `d686c39cbb0`):

- `cargo test --release -p simple-compiler --lib --features llvm llvm_int_narrowing_cast_drops_the_high_bits`: 1/1 PASS (`rc=0`).
- Four-lane probe (`interpreter`, strict `jit`, `cranelift` native, `llvm` native): all print `u8=44 i8=-56 i16=-25536 i32=-1` (`rc=0`).
- `test/01_unit/compiler/jit/seed_llvm_int_narrowing_cast_repro_spec.spl`: 2/2 PASS.
- `test/01_unit/compiler/jit/seed_llvm_int_narrowing_cast_prevention_spec.spl`: 2/2 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane14_2026-12-22.md`.
