# Minimal application target qualification

**Source inventory:** release/1.0.0 at 879f159a34ab4ccc868119d06c6721566d3fe9a4.
**Status:** planned, no cross artifact or target execution claimed by this audit.

## Admission and ordering

1. Require admitted, source-matched host compiler with exact executable hash, source tree, runtime family, linker, target and real Hello compile/run receipt. Reuse the independent host bootstrap owner. Never relabel seed, fallback or older binary as current pure-Simple producer.
2. Run one minimal artifact build at a time while host CPU/disk are reserved. Stop if the target toolchain, runtime archive, sysroot or runner is missing, or if the compiler is not admitted. No broad bootstrap duplication or generated source modification.
3. Independently build M00, M10, M20 and M30 from the existing canonical fixtures in test/03_system/app/compiler/feature/fixtures. Preserve exact source and build flags. Do not substitute the older lowercase greeting or omit argv/flush semantics.
4. For each emitted artifact inspect actual binary machine, class, format, entry, import/NEEDED and ABI. Bind the artifact SHA256 and exact linker receipt to the requested target. A successful link alone is cross-link evidence only.
5. The existing test/03_system/app/compiler/feature/compiler_minimal_app_contract_spec.spl executes the native artifacts named by SIMPLE_MINIMAL_APP_BIN_DIR. Run it on the actual target with an admitted target runner, or execute the same exact manifest invocations directly through a supported emulator as a distinct emulation lane. The SSpec runs native targets directly; do not pass an emulator or foreign binary as the native program. Check all expected stdout/stderr bytes and exits, including zero/extra args, mismatch, spaces, quotes, empty Unicode and supplementary characters. No newline normalization.
6. Native-host timing and named peak memory are separate from emulated measurements. Use the established direct-launch/memory collector rather than wrapper elapsed or host peak RSS. No target performance ranking from QEMU relative to native execution.
7. Existing scripts/check/check-cross-compile-matrix.shs is the Linux-host full lint/test-runner matrix for supported triples and both linkers. Reuse its target/preflight/linker proof and bounded memory policy. That script uses --help for execution and cannot alone qualify the minimal-app contracts. For broader lint/test artifact qualification invoke its documented --builder and explicit --targets/--artifacts options, never claim M00–M30 acceptance from its exit status.

## Finite smoke matrix

| Lane | Target triple | Initial evidence scope | Availability gate |
|---|---|---|---|
| 1 | x86_64-pc-windows-gnullvm | Independently built M00–M30, PE machine/entry, direct native exact output, size/startup/peak working set/private commit | Current admitted Windows host compiler; existing startup owner |
| 2 | x86_64-unknown-linux-gnu | Independently built M00–M30, ELF machine/entry, native Linux exact output, size/startup/peak RSS | Admitted Linux producer or authorized cross artifact plus actual Linux host, valid sysroot/runtime |
| 3 | aarch64-unknown-linux-gnu | M00 and M10 cross-link proof, then exact M00–M30 through native hardware or validated qemu-user if available | Appropriate runtime/sysroot linker proof, actual qemu-aarch64 availability |
| 4 | i686-unknown-linux-gnu | ELF32 M00/M10, then M20/M30 if link and runner pass | Appropriate compiler-rt/libunwind/sysroot; actual qemu-i386, no libgcc dependency |
| 5 | riscv64gc-unknown-linux-gnu | ELF64 RISC-V M00/M10, then argv contract when runner available | Supported compiler-rt/sysroot and actual qemu-riscv64 |
| 6 | armv7-unknown-linux-gnueabihf | ELF32 ARM M00/M10, then argv contract when runner available | Supported runtime, sysroot and actual qemu-arm |
| 7 | aarch64-pc-windows-gnullvm | PE32+ ARM64 cross-link and imports | Actual ARM64 llvm-mingw/runtime; native ARM64 device for execution |
| Subsequent | FreeBSD, SimpleOS, freestanding, remaining supported widths | Explicit target-specific acceptance | Actual loader/guest/board and runtime capability, not host substitution |

For GNU Linux x64, arm64, i686, riscv64gc and armv7 the triples are from the existing cross-compile matrix. Record actual supported triple names from the producer's target registry at execution. Win ARM64 remains construction-only without a native target. The existing matrix also lists FreeBSD, SimpleOS and bare metal, but those are deferred until the hosted smoke lanes have valid artifacts. Firmware has no ordinary process argv/exit; use the existing board-specific marker contract, not these hosted fixtures.

## Existing acceptance and receipt

| Gate | Required evidence |
|---|---|
| TGT-01 | Source/producer identity, exact runtime and linker, literal entry/flags, artifact hash, no fallback |
| TGT-02 | Actual format, class, machine and imports; reject wrong-machine, missing/empty executable, libgcc where forbidden and stale link receipt |
| TGT-03 | M00 zero stdout/stderr and exit 0; M10 exact 12 LF bytes; no stdout normalization |
| TGT-04 | M20/M30 exact values and error exits from manifest, direct argv, native quoting/Unicode |
| TGT-05 | Unsupported runner/toolchain gets explicit unmeasured/blocked status, not PASS or zero latency |
| TGT-06 | Artifact/deployment closure, native elapsed and named memory metric in separate timing/profiling receipts |

Use the existing modern SSpec (canonical minimal application contract) rather than a second duplicate fixture implementation. The prior native runner preflight did not reach assertions; actual target execution remains pending. Retain raw stdout/stderr, exit, engine/format receipt, exact argv, clock/collector, cache state, and all negative gate reasons.

## Availability snapshot

Windows: clang, clang-cl, llvm-readobj and x86_64-w64-mingw32-clang are visible. No qemu-system-x86_64 or qemu-aarch64 was found in Windows PATH. Local toolchain directory contains Linux musl sysroot directories for x86_64, x86, arm64 and RISC-V; presence does not prove ABI, target runtime or linker readiness and is not equivalent to GNU sysroots.

WSL ubuntu-p2 is installed but was stopped at inspection. No WSL startup or cross-build was requested by this lane while the admitted host compiler owner reserves resources. The historical WSL environment had restarted during earlier component work; all new receipts must be saved on persistent storage. Current GNU target sysroots, qemu-user binaries, actual runtime archives, host producer and native execution remain unverified. Do not trigger a broad cross build until the host gate and actual resources are established.

This is a finite test plan, not a claim of current target support. Run the independent lowest-cost successful hosted target first, record construction and execution separately, then widen only within available resources.
