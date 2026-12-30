# Float boxes of an optional given to a type parameter, 24 December 2026

Host: linux aarch64. Seed 9d3d41a3469e (9d3d41a3469e02583fdc37eb46e5ca912e2ac0fbc13da951e34ab8051564fc42), release build without LLVM. Source d3a2273384f6269ee371c9567b8477b317e30f05; the build was made before one line of a comment was added to mir_inline.rs and before the rebase, which changed no Rust source. Before: e25b17ac2688 (#20378).

Peak memory in MB, JIT, 1 million passes. An empty loop is 32.

| form | before | now |
|---|---|---|
| first(h, 9.0) | 195 | 32 |
| first(nil, 9.0) | 112 | 32 |
| val y: f64 = first(h, 9.0) | 193 | 32 |
| first(h, 9.0) + first(h, 1.0) | 341 | 32 |
| first(Some(0.5), 9.0) | 223 | 83 |
| first(0.5, 9.0) | 121 | 69 |
| Slot<f64>(v: h) | 126 | 128 |

The last three stay open: seed_jit_float_option_literal_and_field_leaks_2026-12-24.

seed_optional_payload_places_spec 9/9 (two examples are new: type_parameter_growth fails on e25b17ac2688 in the JIT with 93 MB of growth; type_parameter_kept checks values that a callee answers, stores or wraps, and passes on both seeds). seed_row_programs_spec 21/21, dotq_cross_engine_parity_spec 21/21.
