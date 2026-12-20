# RV64 native hello toolchain

REQ-SOS-RV64-HELLO-HOST-TOOLCHAIN is covered by
`test/03_system/os/rv64_hello_kernel_host_toolchain_spec.spl`. Its host
fixtures exercise LLVM discovery, missing tools, diagnostics, ELF inspection
and the serial evaluator. The compiler and firmware run separately.

Run `sh scripts/check/check-simpleos-riscv64-hello-world-in-guest-opensbi.shs`
with a RISC-V capable clang, LLD, LLVM tools and QEMU on PATH. The default
compiler is `bin/simple`. Set `SIMPLE_BIN` for an isolated checkout.
`RV64_HELLO_BACKEND=cranelift` requires a compiler with the Cranelift bridge.

The LLVM path emits a relocatable RV64 object. It links the Simple entry
with crt0, the trap and stack initialization code, and the guest UART runtime.
OpenSBI loads the resulting image as its firmware payload. The serial log
under `build/os/riscv64_hello/run/` must contain the guest program's own
`HELLO_NATIVE_SIMPLEOS_RISCV64_OK` line. This exercises supervisor mode.
The interpreter and userspace filesystem launch have separate gates.
