# Windows in-process object generation for fresh native applications

## Observed cost

On a loaded Windows x86-64 host, the rc.75 self-host diagnostic reported 17,680 ms in native compilation of one module. Linking then failed to resolve the runtime source directory. This sample measures one phase and provides no completed application build time.

An independent control compiled the IR below using clang on the same loaded host. PowerShell Stopwatch covered process invocation through exit. The clang time trace reported 143,477 microseconds for Total ExecuteCompiler. Wall time was 4,602 ms. The resulting 761-byte object began with the COFF machine field 0x8664 and clang exited successfully. The residual includes driver activity, scheduling and trace overhead. The samples do not establish which component dominates Simple or what an unloaded build costs.

```llvm
target triple = "x86_64-pc-windows-msvc"
declare i32 @puts(ptr)
@msg = private constant [6 x i8] c"hello\00"
define i32 @main() {
  %v = call i32 @puts(ptr @msg)
  ret i32 0
}
```

```powershell
clang -target x86_64-pc-windows-msvc -O0 -c -x ir input.ll -ftime-trace=trace.json -o output.obj
```

A second control loaded the installed LLVM-C.dll directly, parsed the same IR and constructed an x86_64-pc-windows-msvc target machine with CPU x86-64 and feature +sse2. LLVMTargetMachineEmitToMemoryBuffer returned a 669-byte COFF object (machine 0x8664) in 4,061 microseconds. This interval covers the emission call only. DLL loading, target initialization, IR parsing, target-machine setup, linking and application execution fall outside it.

## Open implementation and acceptance work

At release revision 904451bf, the LLVM library plugin already emits objects with llvm_target_machine_emit_to_memory_buffer. The shipped-profile candidate core_host_slim re-exports backends_host_only, which excludes the LLVM-lib closure. The full registry includes it. Its direct compiler constructs LlvmTargetConfig.for_target_portable_numeric(options.target, nil). The native driver must preserve the caller's retained triple, CPU and features when selecting a provider. The Cranelift adapter has an AOT object emitter, but backend_helpers documents a named trap for its target-triple constructor in the self-hosted C runtime. The custom native backend documents ELF and Mach-O output.

The native AOT driver and LLVM library plugin owners should exercise an explicit in-process provider on the shipped Windows host. First prove that it consumes the retained target configuration and emits a linkable COFF object for an application with an external runtime call. Compare observable output and exit status with the external LLVM provider, test requested CPU/features and unsupported configurations, and verify that object emission spawns no compiler child. Keep provider errors visible. Include static initialization in the executable parity test.

After those checks pass, measure a fresh source and output path with warm libraries, including final link, on an idle host. Record compiler and host identities, independent trials, cache provenance and the corresponding Go timings. The requested acceptance threshold is 500 ms for a runnable Simple executable, with a separate comparison against Go.
