# Seed array reverse lookup

The signed and floating array wrappers previously returned -1 for repeated
values. HIR lost the converted needle during dynamic fallback. MIR passed a
raw scalar and tried to unbox the raw position. Typed array calls now use
the dedicated reverse lookup with a tagged needle and i64 result.

## Acceptance evidence

GPT-6.3 Astra reviewed the common compiler lowering at 7607d0b605afe7fba1c1aab4b3e623c7130197a8.
The type rules and call representation are shared across host targets.
Linux x86_64 qualifies for this fix. Other hosts require independent release
qualification. AArch64 was not run.

The standalone test pinned a verified core-C capsule built from release
base be25f59482d with this change. All 77 producer checks passed.
The archive SHA-256 was
4dc3aa0fb4808fdac86926e3ce5b6b0be49f7f579372ac8aa89252dda75c536b.
Rebuild older capsules to provide the typed reverse entry point.

The pinned_reverse_lookup test in src/compiler_rust/compiler/tests/array_last_index_of_jit.rs ran one
Cranelift executable from test/fixtures/native/array_last_index_of/main.spl.
It exited successfully and printed `array-last-index-of PASS`. The fixture
checks repeated and absent values, a fractional needle, exact and inexact
integer conversion at 2^53, and the byte offset of the final é in éaé.
The static JIT and native project builds had returned failure mask 36 before
the HIR correction. Both then passed. The interpreter passed separately.

To reproduce from src/compiler_rust, run
`cargo test --offline -p simple-compiler --test array_last_index_of_jit pinned_reverse_lookup`.
By default the test builds a fresh capsule. This run selected the separately
built capsule with SIMPLE_REVERSE_TEST_CAPSULE.
