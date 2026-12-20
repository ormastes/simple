# Native ELF function sections

The `native` plugin emits one executable input section for each x86-64, AArch64 and RV64 object. A relocation-free unused function survives section garbage collection whenever it shares the entry section. The native layout spec exercises this boundary with real emitter bytes and the pure linker’s reachability pass. Qualification of smaller final executables remains open.

## Implementation and qualification TODO

1. Record the selected backend, compiler hash, object and final link inputs for each independently built M00–M30 fixture. Inspect the executable link map to identify retained bytes attributable to a shared section.
2. In `native_elf.spl`, assign each encoded body its section index before generating symbols or relocations. Preserve weak binding and data symbol ownership. Express relocation sites and RV64 HI/LO anchor values relative to their owning section. Preserve ordering, instruction alignment and phase boundaries in the final image. Keep XRay records associated with their parent and exercise unwind and initialization roots.
3. Link identical objects with GC enabled and disabled. Verify an address-taken function through a live data relocation, a strong override of a weak definition, and an unreachable function. Assert the unreachable function disappears only in the enabled link. Inspect target relocations and placement on each supported ELF64 architecture, then run the linked controls on their corresponding hosts or emulators.
4. Recompile the minimal applications through their normal backend selection. Compare final executable sections, mapped segments, output and exit status. Report startup measurements separately from size changes.
