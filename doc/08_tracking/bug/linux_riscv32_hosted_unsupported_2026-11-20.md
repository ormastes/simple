# Hosted riscv32 Linux native-build is unsupported (fail-closed)

Status: OPEN (P3) — 2026-12-19 w2b-reconcile: moved from blocked (no missing physical HW)
- Severity: P3
- Found: 2026-11-20 (ubuntu-p2 cross matrix: row linux-rv32 `riscv32-unknown-linux-gnu` cannot build lint/test-runner)
- Component: compiler native link (`src/compiler/70.backend/backend/llvm_native_link_orchestrator.spl`)

## Observation
The surface symptom was rustup having no prebuilt std for `riscv32gc-unknown-linux-gnu`, but that only came from the
lane script building the Rust `simple-native-all` runtime. The real gap is in the compiler: hosted RV32 is deliberately
fail-closed. `native-build` prints `host C runtime/entry compilation unsupported: target 'riscv32-unknown-linux-gnu'`.
Bare-metal RV32 objects are supported.

## Evidence
- `llvm_native_link_orchestrator.spl:253` emits the "host C runtime/entry compilation unsupported" error.
- `scripts/check/check-llvm-simd-row-native-arch.shs:184` `check_unsupported_riscv32_hosted` pins the rejection.
- `scripts/check/check-bootstrap-portability.shs:877` requires that check to be invoked (body checked just below).
- `doc/06_spec/01_unit/compiler/backend/hosted_c_target_guard_spec.md:381` "fails hosted RV32 closed without borrowing an RV64 toolchain".

## What is needed
An owner decision on whether hosted rv32 Linux is in scope. If yes: a hosted rv32 C runtime/entry plus a cross C toolchain
(`clang --target=riscv32-linux-gnu`, rv32 libc sysroot, compiler-rt), then flip the three gates above.
No spec added: the existing rejection spec pins current behaviour.

## Addendum 2026-12-06 (lane p3-k2) — still blocked (owner decision + Linux cross host)

Re-verified at `origin/release/1.0.0` (`c8f2ea06adc`): hosted RV32 stays
fail-closed — `llvm_native_link_orchestrator.spl:352` still emits `host C
runtime/entry compilation unsupported` (the error moved from the recorded
:253), with `check-llvm-simd-row-native-arch.shs` and the hosted-C-target
guard spec still pinning the rejection. What is needed is unchanged: an
**owner decision** on whether hosted rv32 Linux is in 1.0 scope; only if yes,
a **Linux host** with the rv32 cross toolchain (`clang
--target=riscv32-linux-gnu`, rv32 libc sysroot, compiler-rt) to build the
hosted C runtime/entry and flip the three gates. Not a Windows-lane fix.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-verified on ARM64 Linux (`thor`, HEAD `4892c7549c3`, seed `f900ca27a8 --mode=interpreter`):
  - `test/01_unit/compiler/backend/hosted_c_target_guard_spec.spl` -> `26 total, 26 passed, 0 failed` (fail-closed rejection pinned).
- Remains `open` pending owner decision on hosted rv32 Linux 1.0 scope and rv32 cross C toolchain.

## W15-RISCV Verification (2026-12-27, linux_aarch64_thor, `d79c435f3f6`)

- Confirmed no rv32 Linux cross sysroot exists on `thor` (`/usr/riscv*`, `/usr/lib/riscv*`, `/opt/*riscv*` absent).
- `test/01_unit/compiler/backend/hosted_c_target_guard_spec.spl` hit `timeout -k 5 180` (`RC=124`) on `FRESH_SIMPLE phase3-a`.
- Disposition: remains `open` (deferred past 1.0.0; owner product-scope decision + rv32 cross C toolchain pending).
