# Specs build MirFunction without its required fields

- **Date:** 2026-12-23
- **Status:** OPEN
- **Severity:** P3
- **Component:** compiler specs that construct MIR by hand

`MirFunction` (`src/compiler/50.mir/mir_instruction_graph.spl`) has fields without a default. 314 of the 419
constructors in `test/` leave out one or more of them, in 133 files. Most often missing are `gpu_target`,
`gpu_backend_order`, `unroll_factor`, `pipeline_ii` and `memory_banks`.

The self-hosted compiler refuses such a constructor. Seen with rc.78 (sha256 73715301) on
`test/fixtures/compiler/cranelift_int_pow_stop.spl` before 5b2879056b4:

    E_ATTR_REQUIRED_UNINIT: required field `compiler.mir.mir_instruction_graph.MirFunction.gpu_target` is not
    initialized at this construction; it declares no default

The Rust seed does not check it. So these specs pass on the seed only, and a pass says nothing about the self-hosted
compiler. Only the one fixture was run on rc.78; the other files are found by reading the constructors.

Files with the most cases: `backend/vhdl_backend_spec.spl` (35), `backend/native/isel_riscv32_spec.spl` (25),
`mir_opt/fs_optimization_spec.spl` (22), all under `test/01_unit/compiler`, and
`test/fixtures/compiler/native/rv64_isel_builders.spl` (17).

5b2879056b4 corrected 15 files of the Cranelift adapter. Three files that also use it are still incomplete:
`cranelift_gemm_fusion_spec.spl`, `global_addr_llvm_cranelift_spec.spl` and
`llvm_cranelift_dense_array_bitmanip_opt_spec.spl`.

## Repair

Add the missing fields at each constructor, or give the specs one shared builder. A default on the fields would hide
the same omission in the compiler itself.

Done when no constructor in `test/` lacks a required field and rc.78 or a later self-hosted compiler reports no
E_ATTR_REQUIRED_UNINIT for two of the corrected files.
