# Pure-Simple Cryptography ARM64 Baseline Report (`release/1.0.0`)

- **Date:** 2026-12-06
- **Host Architecture:** `aarch64` (14 cores, ARMv9/Neoverse-class ISA flags: `fp asimd evtstrm aes pmull sha1 sha2 crc32 atomics sha3 sm3 sm4 sha512 sve sve2 sveaes svepmull svebitperm svesha3`)
- **Benchmark Harness:** `test/perf/crypto_aarch64_bench.spl`
- **C Reference Baseline:** OpenSSL `3.0.13 30 Jan 2024` (`OPENSSL_armcap=0xfd`, hardware AES/PMULL/SHA-2 enabled)

## 1. Native AOT Build Status (`bin/simple native-build`)

**AOT C parity on ARM64: UNMEASURED / BLOCKED on this host.**

Attempting `SIMPLE_LIB=/tmp/simple-crypto-wave2/src /home/yoon/dev/simple/bin/simple native-build --source /tmp/simple-crypto-wave2/src test/perf/crypto_aarch64_bench.spl -o /tmp/crypto_aarch64_bench` exited non-zero after 3m38s with:
- Host LLVM/Clang toolchain absent (`llc-20..16`, `llc`, `clang-23..16`, `clang` not installed on PATH; only `/usr/bin/gcc` present).
- 24 modules failed MIR/codegen lowering with caught ICE (`build/ice/3554878_n1884823612573356396/ice_receipt.tsv`, `failed_modules=16`, link blocked).

Per policy, no native AOT C parity claim is declared here.

## 2. Measured Scalar Cranelift JIT vs OpenSSL 3.0.13 (ARM64)

Pure-Simple scalar implementations executed via `/home/yoon/dev/simple/bin/local/simple test/perf/crypto_aarch64_bench.spl` (Cranelift JIT, warm-up + measured loop):

| Algorithm | Input Size | Pure-Simple JIT (MB/s) | Pure-Simple ns/op | OpenSSL 3.0.13 ARMv8 ISA (MB/s) | Notes & Bottleneck Attribution |
|---|---:|---:|---:|---:|---|
| `xxh3-128` | 1 KiB | 68.22 | 15,008 | n/a (not in OpenSSL) | Scalar 64-bit limbs; upstream `xxHash` C baseline pending M2/M3 AOT. |
| `xxh3-128` | 16 KiB | 561.63 | 29,172 | n/a (not in OpenSSL) | Amortizes fixed setup; scales to >560 MB/s even before AOT/NEON. |
| `blake3-256` | 1 KiB | 19.46 | 52,608 | n/a (not in OpenSSL) | Scalar 1-chunk path; upstream BLAKE3 C + multi-chunk NEON queued for M3. |
| `blake3-256` | 16 KiB | 18.20 | 899,742 | n/a (not in OpenSSL) | Sequential scalar chunk loop without NEON 4x chunk batching. |
| `sha256` | 1 KiB | 18.60 | 55,048 | 1,350.64 | ~72.6x behind OpenSSL ARMv8 SHA-2 crypto extensions (`OPENSSL_armcap=0xfd`). |
| `sha256` | 16 KiB | 27.82 | 588,821 | 1,638.55 | ~58.9x behind OpenSSL ARMv8 SHA-2; M3 target is ARMv8 `sha256h`/`sha256su*` lowering. |
| `sha512` | 1 KiB | 67.83 | 15,095 | 834.22 | ~12.3x behind OpenSSL ARMv8 SHA-512; scalar `i64` in-place schedule performs 4x faster than SHA-256 JIT here. |
| `sha512` | 16 KiB | 112.08 | 146,176 | 1,003.04 | ~8.95x behind OpenSSL ARMv8 SHA-512; M3 target is ARMv8 `sha512h`/`sha512su*` lowering. |
| `aes-256-gcm` | 1 KiB | 0.07 | 13,465,114 | 2,226.02 | Scalar S-box + `rt_bytes_u8_at` per-byte boundary + bit-by-bit GF(2^128) GHASH. |
| `aes-256-gcm` | 16 KiB | 0.06 | 239,919,125 | 2,319.45 | Dominated by bit-by-bit GHASH (`gf128_mul`) and `rt_bytes_u8_at` calls; M3 needs 4-bit/8-bit GHASH table + ARMv8 `aese`/`aesmc`/`pmull`. |

## 3. Next Engineering Priorities (M2/M3)

1. Unblock ARM64 `native-build` AOT (install/pin LLVM `llc`/`clang` and fix the MIR/codegen ICE on `lib.common.crypto.*`).
2. Replace `aes_gcm.spl` bit-by-bit `gf128_mul` and per-byte `rt_bytes_u8_at` lookups with word-packed 4-bit Shoup GHASH tables on the scalar oracle before adding ARMv8 `aese`/`pmull` and x86-64 `aesenc`/`pclmulqdq` intrinsics.
3. Add paired 30-batch A/B runner (`R = Simple / C`, 95% CI upper bound `<= 1.00` / `<= 1.05`) once AOT builds succeed on named Linux x86-64 and ARM64 runners.
