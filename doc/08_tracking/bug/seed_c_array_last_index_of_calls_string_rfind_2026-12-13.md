# Seed array reverse lookup

**Status:** FIXED (P2). Projected from the recorded tracker disposition.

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

## AArch64 verification

A fresh Linux AArch64 seed and C capsule built at release merge
`70b4c6cd5817d21f3ae7bdba7c02158055caf74e` produced
`integer_index=2 float_index=2` on the original duplicate-element fixture.
Both wrappers box the needle, call `rt_array_last_index_of`, and return its raw
index directly. The official reverse fixture printed `array-last-index-of PASS`.
The capsule producer passed 77 checks, and each link used a byte-identical
snapshot of the selected archive.

| Artifact | SHA-256 |
| --- | --- |
| Seed executable | `7987e098799c4f8febccfe6aa2e12209b184b53166dad5c80dca71ea3dbf0523` |
| C archive | `60a460465f82f54d30abd75a52cc1357262aede2e3d19862e5939744a3df16db` |
| Duplicate-element executable | `05535faa5484c02a6020839fd15660b67a993326f4b15d44c3898deb6b6c8b10` |

The original contextual fixture (SHA-256
`ac2d589032261d2159bb9c9ae891f1d9e87cea1b66c78c686cf1ea417ebd71af`)
advanced from exit 5 at reverse lookup to exit 0. The expanded fixture at
`a161825c6629bc74056377566cecc106ad5b760b` exited 12 at
`values.has(evaluate_needle(1))`. That membership failure remains open.
