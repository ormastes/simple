# Zero divisors in native Cranelift builds with a verified C runtime

The seed compiler reserved the integer zero-divisor reporter for the JIT.
On Linux x86_64, division by zero in the hosted arithmetic fixture raised
SIGILL with empty stderr. The verified C capsule now selects the same
cold reporter in native code. The capsule owns the reporter symbol.
Standalone objects keep their existing runtime dependencies.

## Executable verification

From src/compiler_rust run

    cargo test --offline -p simple-compiler --test array_last_index_of_jit zero_divisor

At 7d8d2def876bc9baf8c10a18dc0acc718c566ed0 the pinned test compiled test/02_integration/compiler/hosted_simple_core_arithmetic/main.spl and ran the adjacent check.shs.
Valid division and modulo returned 42 and 6 with no output. Both zero paths
returned 1 with the exact expected stderr and empty stdout. A second test
verified that a standalone arithmetic function with a dynamic divisor had
no relocation to rt_trap_div_zero. Both tests passed on Linux x86_64.
The linked archive digest is recorded in the receipt.

The Simple parity specs in the tracking record describe the corresponding
JIT behavior. The native acceptance evidence comes from the Rust integration
test and shell oracle above. The fix is shared before target instruction
selection. AArch64 qualification remains independent.
