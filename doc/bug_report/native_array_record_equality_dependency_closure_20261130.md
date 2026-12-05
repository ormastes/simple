# Native equality rejects independent arrays of identical dependency records

The AArch64 LLVM build of the measured signed CUDA cutover reached CPU ready and resolved the CUDA catalog, then rejected canonical publication with `DependencyClosureMismatch`. The frozen source was `7a584170a05bbf3dfceeb4afff85f6a8f0de6920` and the ELF SHA-256 was `8bf76b1e43374bb9cef6841ecf3082078c36fd31c47a2ce8c9772d5519aa8eef`.

Publication recomputes the dependency closure. The root and closure digests matched, and both separately allocated arrays held one resolved dependency. The LLVM call to `rt_native_eq` returned false for those arrays. It returned true for two separately allocated empty arrays earlier in the same executable. The saved debugger log is `/tmp/processing-measured-app-corrected.tzgRs0/trace-closure-equality.log`, SHA-256 `a7054b92a3a01c890cb8358b2730d3d20cdedb8c52bb4a987e4cbceb842ebdb8`.

The native array comparator descends through arrays and enum values. When it reaches unrecognized record values it can only establish equality from identical handles. Production publication requires exact ordered field equality, including depth, even when the dependency records were independently allocated. The publication-specific repair uses explicit field equality and preserves the depth check, which is independent of the closure digest.

For general equality, establish the language contract for value records and reference objects before changing lowering. Add native and interpreter parity tests for separately allocated records of the same type, arrays of those records, a changed field, and reference types whose equality contract requires identity. Qualify the general language repair separately from publication admission.
