# Fresh-local checked byte array loop

Executable spec: test/01_unit/compiler/mir_opt/collection_fresh_array_loop_spec.spl

| Acceptance | Evidence |
|---|---|
| Admitted fresh owner and exact unique-entry mandatory header shape | Real CollectionOptimization moves one original length query to the end of entry; original MIR and checked getter retained |
| Zero-trip and invalid byte index | First length query remains mandatory, checked sentinel read retained; no unchecked operation |
| Absent or revoked partial runtime authority | Original header query and zero hoist counter |
| Receiver argument, alias, foreign allocation, non-first query, foreign length | No transform |
| Growth, callback, reassignment, length rewrite, unchecked read, malformed ABI, exit escape | No transform |

The SSpec builds production MirBuilder functions and invokes the actual collection pass with explicit runtime-owner admission. Run with the admitted self-hosted runtime from the source root:

    <admitted-simple> test test/01_unit/compiler/mir_opt/collection_fresh_array_loop_spec.spl --mode=interpreter

Retained provisional native component evidence proves the exact ownership/graph helper with minimal fixture types. It is not an integrated SSpec pass, actual release provider admission, or emitted performance result. See doc/03_plan/compiler/perf/fresh_array_length_hoist_activation_2026-12-02.md for the proof boundary and unresolved activation requirement.
