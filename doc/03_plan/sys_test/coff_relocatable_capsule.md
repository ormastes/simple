# COFF capsule execution evidence plan

Status: native execution and all 16 Simple scenarios are unrun.

Requirements inherit the existing strict Stage 4 ownership, exact-public-
manifest, constructor/TLS, provider-disjointness and immutable-receipt gates.
This plan does not replace those gates or select a weaker target contract.

The manual COFF probe mode uses qualified self-hosted producers, normal
resource policy and the existing host/target Hello checks. Each Windows ABI
gets its own executable, toolchain environment and retained artifact.

1. Compile normal C/C++/assembly objects with the supplied pinned Clang.
2. Execute the actual Simple writer probe over those bytes.
3. Inspect actual COFF records and LLVM tool output for exact public symbols,
   STATIC private definitions, duplicate-local identity, addend four, metadata
   index remapping, COMDAT selection and weak resolution.
4. Link with the explicitly bound LLVM linker and execute each resulting PE.
5. Mutate real emitted objects and require controlled exit one, the specific
   error and no output; crashes and loader failures are failures.
6. Preserve source/tool/input/output hashes, argv, output, exits and cleanup.

Five positive fixture cases and three negative cases are initial boundaries.
Nine checker assertions previously passed and are persisted for CI. Synthetic
unit bytes and administrative missing-tool checks never qualify a capsule.

After fixture success, run all Simple scenarios and the actual selected
17,975,576-byte backfill input. Verify frozen-input memory, output section
limits, real feature coverage, deterministic output, elapsed time and max RSS.
Only then consider production dispatch integration and unchanged admission.
