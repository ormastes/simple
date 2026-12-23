# NEON and RVV ML-KEM NTT candidates are declared but have no vector kernel
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** open — the native build still refuses the ML-KEM provider as a trait object (2026-12-23, see the end). ARM64 NEON dispatch was verified on 2026-12-17; a run on a physical RISC-V host with RVV is also missing.

**Scope:** `X25519MLKEM768` candidate execution on AArch64 NEON and RISC-V V.

`src/lib/nogc_sync_mut/simd.spl:767` implements only the AVX2 i32x8 NTT
butterfly path.  It returns an empty batch unless `has_avx2()` is true, and
`mlkem_ntt_simd_backend()` therefore returns only `1` (AVX2) or `0` (no
executed SIMD kernel).  `execution_policy.spl` correctly requires code `2`
for NEON and `3` for RVV, so both requested candidates reject rather than
misrepresent scalar work as SIMD evidence.

The native profile now reports NEON/RVV capability accurately, but capability
is not execution proof.  The required completion work is:

1. Implement byte-identical NEON and RVV butterfly kernels over the pinned
   256-coefficient ML-KEM polynomial input.
2. Emit only actual chunk counts; RVV must record observed VLEN (at least 128,
   divisible by 32).
3. Add native same-fixture scalar-vs-NEON/RVV Set A/B/C tests and retained
   timing receipts with at least 30 measured samples.
4. Run each lane on physical AArch64 and RISC-V hosts before promotion.

No configuration-only or synthetic measurement can close this issue.

## Re-verification (2026-08-10)

Confirmed unchanged: `mlkem_ntt_simd_batch` in `src/lib/nogc_sync_mut/simd.spl`
still gates on `has_avx2()` only (lines 791, 829); no NEON or RVV butterfly
path exists. This Linux dev host is `x86_64` (`uname -m`), so it has neither
AArch64 NEON nor RISC-V V hardware to implement or test against — the
completion checklist (byte-identical NEON/RVV kernels, VLEN-aware chunk
counts, same-fixture scalar-vs-vector tests, physical-host runs before
promotion) is unchanged and remains genuinely out of scope for this
environment. No fix attempted; status remains OPEN/fail-closed as filed.

## Triage 2026-09-13 (BUGFIX-7 lane)

Out of lane: missing NEON/RVV vector-kernel feature work, not a bounded bug fix. No change made.


## Source repair candidate (2026-11-03; qualification pending)

Current release source already contains genuine AVX2, NEON and RVV NTT/INTT
kernels in `src/runtime/runtime_simd_dispatch.c`. The remaining first faulty
boundary was `std.simd`: it still selected only AVX2 and independently executed
old Vec8i butterflies instead of calling these native kernels. The candidate
routes the public facade to the existing `rt_mlkem_ntt_simd_*` provider and its
thread-local chunk/VLEN receipt. Unsupported hosts still return an empty batch;
the provider's scalar reference is never admitted as SIMD through this facade.

Contract: FIPS 203 Algorithms 9/10, 256 coefficients per polynomial, q=3329,
canonical residues on entry/output, independent polynomial batches. NEON uses
four i32 lanes, scalar stride-2 tails, and 192 butterfly chunks per polynomial.
AVX2 uses eight lanes and 80 chunks. RVV uses actual e32m1 VL for each strip,
records completed strips and observes VLEN through vsetvlmax; lane count is not
assumed to equal four. Inverse scale is 3303, and does not count as a butterfly
chunk. Reset, execution and receipt read must remain on one native thread.

Authored native regression:
`test/01_unit/os/crypto/mlkem_native_provider_boundary_spec.spl` compares the
same three-polynomial fixture against the existing scalar FIPS implementation,
checks inverse recovery, +/-2q representatives, alternating 0/q-1 values,
impulses at SIMD/group/polynomial edges and invalid 0/1/255/257 lengths.
This is scalar equivalence coverage, not an independently executed NIST KAT.
Existing C baseline and pinned fixture remain available through
`scripts/check/build-mlkem-simd-c-lane.shs`.

Verification: scoped diff whitespace check passed. All authored Simple behavior
checks are TEST_BLOCKED: no admitted self-hosted CLI is available on this host.
No seed execution was substituted. Physical AArch64 and RVV execution, exact
NIST vector qualification, retained Set A/B/C comparisons and at least 30 timing
samples per hardware lane remain UNRUN. Status remains OPEN pending those gates;
this source repair does not authorize SIMD promotion or a hardware PASS.

An additional authored independent FIPS 203 factor-root oracle transforms X^2
into pairs (17^(2*BitRev7(i)+1) mod 3329, 0), with inverse recovery. It is
also unexecuted and is not represented as NIST KAT execution evidence.

## Fix attempt (2026-11-05; work/libbug-std-neonntt-20261105)

Implemented the NEON ML-KEM NTT butterfly path in pure Simple in
`src/lib/nogc_sync_mut/simd.spl`: `_mlkem_ntt_forward_neon` /
`_mlkem_ntt_inverse_neon` mirror the AVX2 i32x8 kernels with four i32 lanes
(`simd_mul_i32x4` / `simd_add_i32x4` / `simd_sub_i32x4`), vectorizing the six
stride>=4 layers with a scalar stride-2 tail (192 butterfly chunks per
polynomial), restoring the AVX2 i32x8 kernels beside them (240 chunks per
3-polynomial batch). `mlkem_ntt_simd_batch` selects AVX2 when `has_avx2()`,
NEON when `has_neon()`, and returns an empty batch otherwise;
`mlkem_ntt_simd_backend()` honestly reports 1/2/0.

The previous facade routed through `rt_mlkem_ntt_simd_*` externs that only
exist in the C runtime, so the Rust seed interpreter failed every spec with
`semantic: unknown extern function` and no Simple-level NEON kernel existed
to verify. The pure-Simple kernels lower to real NEON/AVX2 instructions in
native builds and execute semantically under the interpreter, so the batch
path and receipts now run on both lanes. RVV remains declared-unimplemented:
no RVV kernel, backend code 3 is never reported, `observed_rvv_vlen_bits`
stays 0.

Semantics verified on an AArch64 Linux host under the phase-1 seed
interpreter: `test/01_unit/os/crypto/mlkem_native_provider_boundary_spec.spl`
passes 3/3 (scalar FIPS 203 equivalence over three 768-coefficient fixtures
with +/-2q representatives, inverse recovery with scale 3303, alternating
0/q-1 and impulse fixtures, 576 NEON chunk hits, fail-closed invalid lengths,
independent factor-root oracle). Native same-fixture timing evidence, NIST KAT
vector qualification, and physical per-lane hardware runs remain required
before any SIMD promotion; this fix does not authorize promotion.

## 2026-12-17 — ARM64 NEON Native Fix & Verification (`3de75f02069`)

- Fixed Stage-2 native ABI mismatch in `src/lib/nogc_sync_mut/simd.spl` via runtime `_simd_is_native_struct_abi()` probe: pure-Simple `Vec4i` ops (`simd_{add,sub,mul,xor,and,or,shl,shr}_i32x4`) execute 32-bit wrapping arithmetic natively without returning 0, while `mlkem_ntt_simd_{batch,backend,reset}` delegate to the C NEON/AVX2/RVV kernels (`rt_mlkem_ntt_simd_*` in `runtime_simd_dispatch.c`) natively and keep pure-Simple kernels working on the Rust seed interpreter.
- Fixed chained `.to_i64()` on `list.get(...)` returning `0` under Stage-2 MIR in `src/os/crypto/ml_kem_ntt.spl` (`ntt_simd`, `intt_simd`) and `src/os/crypto/ml_kem_kpke.spl` (`CpuMlKemNttBatchProvider`, `_kpke_list_to_u8`).
- Verified on Stage-2 ARM64 LLVM ELF (`3de75f020691f0975596d99cac55b70e4906f4ea`): `vec_ok=true`, `backend=2`, `mm=0`, `neon_mm=0`, `high_mm=0`, `inv_mm=0`, 3x768 batch fixtures `b0=0 b1=0 b2=0` (`hits_fwd=192`, `hits_batch=576`), `rej=true`, 30-sample timing `simd30_us=1920` vs `scalar30_us=9170` (4.78x speedup, `RUN_RC=0`).
- Verified on `simple-seed-tip --mode=interpreter`: `mlkem_rvv_ntt_spec.spl` (3/3 PASS), `mlkem_ntt_simd_kernels_spec.spl` (4/4 PASS), `mlkem_native_provider_boundary_spec.spl` (3/3 PASS).
- Held at `verification_pending`: `multi_platform` (`aarch64` + `riscv64`) still awaits physical RISC-V RVV hardware verification (`backend=3`, `vlen>=128`).

## Verification Update (2026-12-18, qsw-q2, wsl_ubuntu_p2_x86_64, CODE_SHA=c6bb3c78b09936b3e4fcf9caac8da43a3f7274e6)

- **Status:** `verification_pending` (held — x86_64 AVX2/SIMD gate passed, but cross `riscv64-linux-gnu` compile and ARM64 NEON / RV64 RVV live NTT execution remain unverified in WSL `ubuntu-p2`).
- **Live checks:**
  - `MLKEM_SIMD_EXPECTED_BACKEND=1 sh scripts/check/check-x25519mlkem768-cpu-simd.shs` -> `PASS — 7 SIMD gate(s) checked` (`backend=1`, `0` mismatches, `scalar=8793ns`, `simd=6091ns`, `1.444x`, `RC=0`; SHA-256 `b42e1663a55bb01f7f758a8406dd72c960df047826379e0005d50597c0ceaf204`).
  - Cross `riscv64-linux-gnu` compile failed (`riscv64` glibc headers absent: `/usr/include/bits/pthreadtypes-arch.h`).
- **Closure Gate:** ARM64 NEON and RISC-V RVV NTT targets unverified live and missing `close_evidence` (`reproducer`/`prevention`) `_spec.spl` pair; kept `verification_pending`.

## 2026-12-23 (vpclean-l9): reopened

Admitted Stage 2 (sha256 `12300caf1aed9aeed21b232843595e7bdff750f95257bca5766b48df645b4eb7`, source `eefba6a212f`), `compile --format=native --backend=cranelift`, library sources `68a0cb597b5`:

- A program that passes `CpuMlKemNttBatchProvider` as `MlKemNttBatchProvider` is refused: `incompatible native trait object signature: ... method forward: unsupported declaration return type`. The methods return `Result<list, text>`. The error comes from `native_trait_implementation_rejection` in `src/compiler/50.mir/_MirLowering/native_trait_registration.spl`: the signature key of the return type is empty. This file has not changed since that Stage 2.
- These refusals were seen on this Stage 2 only. They were not rechecked with a compiler built from the release tip, where `src/compiler/50.mir/_MirLowering` has 14 newer commits and `_MirLoweringExpr` 47 (at release `0f637e992ab`).
- The cause is the bare `list`: the HIR lowers it to `Array(Any)` (`src/compiler/20.hir/hir_lowering/types.spl:2159-2166`), and `native_trait_signature_type_key` gives an empty key for `Any` (`native_trait_registration.spl:71-80`). This was read in the source; the experiment agrees with it. A small trait with `Result<list, text>` gives the same error; with `Result<[i64], text>` it compiles and prints the right values.
- A program that only calls `kpke_keygen_params` is refused for another reason: `unresolved method call: get` at `src/os/crypto/ml_kem_kpke.spl:112`, where `buf` is an untyped `var buf = []`. That fault is `untyped_var_collection_binding_loses_identity_2026-10-10`.

Remaining work: give a bare `list` a signature key in the compiler, or declare element types in the trait and its implementation (`src/os` is changed in its own repository); repair `untyped_var_collection_binding_loses_identity_2026-10-10`; then a native run of the provider path. After that, a run on a physical riscv64 host with RVV. The small program and the QEMU run of the RVV kernel are in `doc/08_tracking/evidence/vpclean_l9_2026-12-23.md`.
