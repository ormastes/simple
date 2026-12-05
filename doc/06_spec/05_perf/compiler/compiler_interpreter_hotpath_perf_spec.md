# Pure-Simple Compiler and Core Interpreter Hot-Path Budgets (`NFR-006`)

Executable spec: [compiler_interpreter_hotpath_perf_spec.spl](file:///C:/dev/wt/perf-rel100/test/05_perf/compiler/compiler_interpreter_hotpath_perf_spec.spl)

## Covered Hot Paths

1. **Lexer Init & NUL Scan (`Lane A`)**: Measures repeated `lex_init` + first-token scan over a 12 KB source buffer.
2. **Module Logical Name Derivation (`Lane A`)**: Measures `module_logical_name_cache_warm` and `module_logical_name_from_path` over paths requiring character sanitization and cache hit reuse.
3. **Incremental Dependency Closure (`Lane B`)**: Measures `dependency_closure_v1` over a 240-node diamond DAG.
4. **Core Interpreter Interpolation & Large Struct Rows (`Lane D`)**: Measures repeated `core_interpret_expr` on long interpolated strings and `val_struct_upsert_field` / `val_struct_find_field_idx` across 250 fields.
