# Seed array membership alias

**Status:** FIXED (P2). Projected from the recorded tracker disposition.

A typed array accepted contains as a boolean builtin. The has spelling
fell through to dynamic dispatch and lost the converted numeric argument.
The compiler now selects contains for a one-argument has call after it has
identified a builtin array receiver. Dictionary and custom receivers do
not enter this branch.

## Acceptance evidence

The Linux x86_64 pinned Cranelift fixture exited 11 before the fix and
printed "array-membership PASS" with exit 0 after it. It checks direct and
effectful membership, one evaluation per call, missing values, exact integer
conversion at 2^53, the adjacent inexact integer, and the i64 upper bound.
The two Simple specs also passed three examples in the library interpreter.

Run the following from src/compiler_rust to reproduce the native case.

    cargo test --offline -p simple-compiler --test array_last_index_of_jit pinned_array_membership

The test verifies the capsule before linking. This run used
SIMPLE_REVERSE_TEST_CAPSULE pointing to a previously built archive with
SHA-256 4dc3aa0fb4808fdac86926e3ce5b6b0be49f7f579372ac8aa89252dda75c536b.

GPT-6.3 Astra reviewed the shared HIR defect at 84f03523c407b7061de37fbeec3f0e9740af31a4.
Rebasing to dfe99747394ad4a3999639c45a0bd86ef9c34bd3 changed only the release base's pure runtime smoke script.
The root cause precedes target code generation. The Linux x86_64 receipt
covers common closure.

## Linux AArch64 qualification

A fresh Cranelift seed built from release merge
`39832d26485c34ba975b9b6e569b959525c70919` compiled the three native
executables against the selected C archive. Each linker snapshot matched the
archive byte for byte. The C runtime sources used by this archive and its
producer script were unchanged from its 77-check build at `70b4c6cd581`.

| Control | AArch64 executable result |
| --- | --- |
| Original focused literal and effectful calls | All four membership results were true. The counter advanced to 1 after `has` and to 2 after `contains`. |
| Official native membership fixture | Printed `array-membership PASS` and exited 0. |
| Expanded contextual fixture at `a161825c662` | Exited 0, advancing past its earlier exit 12. |

The focused MIR uses `Array.contains` for both spellings. The seed SHA-256 was
`26d4144c93302608b52ab6ef2790ac47727d0803e9ce98f57ed945f4365abbab` and
the C archive SHA-256 was
`60a460465f82f54d30abd75a52cc1357262aede2e3d19862e5939744a3df16db`.
