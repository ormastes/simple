# Core Simple Interpreter Hot-Path Budgets (`NFR-006`)

Executable spec: [core_interp_hotpath_perf_spec.spl](file:///C:/dev/wt/perf-rel100/test/05_perf/interp/core_interp_hotpath_perf_spec.spl)

## Covered Hot Paths

1. **Large Struct Field Upsert & Lookup (`Lane D`)**: Measures `val_struct_upsert_field`, `val_struct_find_field_idx`, `val_struct_get_field_idx`, and `val_struct_get_field` across 250 fields (`sum=186750`).
2. **Global Chained Hashmap Probe Scaling (`Lane D`)**: Measures chained bucket lookup steps and latency across 800 symbol keys at `HM_SIZE`.
