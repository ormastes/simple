# Guarded sequence JIT coverage

The integration and system specs use Cargo to run the Cranelift library
tests directly. This keeps an interpreter fallback from hiding a compilation
failure or a bad payload read. Use a checkout with the vendored dependencies
and the Rust compiler toolchain.

- `test/02_integration/compiler/guarded_sequence_payload_spec.spl` runs the
  original byte length regression. A three-byte array and a missing argument
  must contribute three and zero respectively.
- `test/03_system/compiler/guarded_sequence_jit_spec.spl` checks the remaining
  cases, including text equality and concatenation, indexing, slicing,
  bare lifts, positional and named arguments, explicit option consumers
  and invalidated guard proofs.

To execute both groups together, run
`cargo test --offline --locked -p simple-compiler --test guarded_sequence_jit -- --test-threads=1`
from `src/compiler_rust`. Eight passing cases are expected.
