# Open · Pinned C closure capture reads cost 35% more CPU on the tight reader fixture

**Status:** OPEN (P2). Projected from the recorded tracker disposition.

Todo 1125. On Linux AArch64, an 80-million-call reader took median user CPU from 0.69 s to 0.93 s when generated Cranelift closure operations used the verified C descriptor. The retained-argument check and numeric output agreed. This measures a hot loop repeatedly reading one captured integer, with no text allocations inside that loop.

## Reproduce

Start with `test/fixtures/native/pinned_c_closure/captured.spl`. Replace `f(source.substring(0))` with `f(source)`, increase the reader count from 1,000 to 80,000,000, and set the expected sum to 480,000,000. The file used here has SHA-256 `e0d851c78d4790f5ef904a17751968a512c8c07efc450fd5d74d46b2a32bc2fd`.

Compile both executables using the same seed and `compile --native --backend=cranelift --no-strip --map`. For the legacy executable set `SIMPLE_CORE_RUNTIME_PATH` to the capsule directory. For the pinned executable supply `--c-runtime-capsule=DIR`. Inspect both linker maps to establish the selected C archive. Warm both binaries and alternate six timed runs each. All runs printed `read=480000000 kept=24 count=2`.

| Input or output | SHA-256 |
| --- | --- |
| Development seed at measurement | `2c26e690f65b0568bea0a93abb32c7e559140bc8429d664b0584746ac9594bf4` |
| C archive for both links | `38cb9788e2662f1ed06e039f258831059ecf4382cb1baf52f4b41b24f56deda3` |
| Capturing legacy ELF | `4c5b70b8298730b1a3bb95e9d874feddcd011679dc8f74a8b161457609b5eba3` |
| Capturing pinned ELF | `f940da1577369ecddd936369543b9d62f3fe3f87d8b40fedc913235b2730347e` |

| Calls | Legacy user seconds | Pinned user seconds |
| --- | --- | --- |
| Capturing callback | 0.69, 0.69, 0.67, 0.70, 0.69, 0.69 | 0.93, 0.93, 0.93, 0.95, 1.85, 0.93 |
| Named callback without captures | 0.52, 0.53, 0.53, 0.53, 0.51, 0.53 | 0.55, 0.53, 0.53, 0.53, 0.54, 0.53 |

The named callbacks add or subtract three directly. Their legacy object has no get/set-capture relocations. The capture-bearing pinned loop goes through the C descriptor and its registry-validating getter for each hydration. The measurements do not separate dispatch from validation cost. Median RSS for the capturing binaries was 902 and 1,104 KiB respectively.

## Resolution evidence

Compare matched C-backed binaries on both fixtures, preserving the tagged capture bits, shared registry checks, foreign-handle refusal and authored extern linkage. Any amortized capture access needs a lifetime proof from the C allocation owner. A C layout change must remain independent of the Rust closure layout.
