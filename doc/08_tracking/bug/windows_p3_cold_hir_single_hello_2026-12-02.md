# Windows P3 producer rejects a single frozen Hello source after successful HIR lowering (2026-12-02)

Status: **reproduced blocker, root cause not yet isolated**. No relaxation of SCV or cold-HIR admission is justified.

- Frozen source commit `879f159a34ab4ccc868119d06c6721566d3fe9a4`.
- Producer SHA256 `cd01c4f051437846dea413b3519018408fc58247232a36312837d4619449a82d` (retained P3).
- Fixture SHA256 `2976a380c6fdfee06ca2b9452d65bc6a3514862c2a626d64e982503241ada42a`.
- Normal SCV admission succeeded after repairing directory symlink projection (separate evidence: `C:/dev/wt-perf/remaining-host-bootstrap-20261202/{directory-symlink-projection.json,repair-directory-symlinks-final.log}` records native directory handles and clean Git tree). Target `x86_64-pc-windows-gnu`, LLVM, core-c-bootstrap, entry closure.
- Evidence: `C:/dev/wt-perf/remaining-host-bootstrap-20261202/producer-p3-witness2/{receipt.json,build.log}`. Compile returned 1 after 598s; one Hello file parsed and HIR lowered; shard 0/2 claimed 1, zero MIR claims; no linked artifact.

The error is `cold HIR receipt capture failed: cold-hir-module-source-mismatch`. The diagnostic names source index 0, module `test.04_smoke.bootstrap_hello_world`. Parsing the actual printed values independently with an ordinal comparison gave root length 156, source/HIR path lengths 196, exact source == HIR true, source starts with root + `/` true. None of the fields reached the diagnostic's 256-character cap. The current source diagnostic in `cold_hir_semantic_seed_v1.spl` reports this row only if prefix checking fails, the retained HIR path differs, or `module.name` is empty. Its current text does not disclose which condition failed. Source admission's `cold_hir_source_inventory_row_v1` checks the prefix; `_cold_hir_source_path_error_v1` checks nonempty module name and exact source path. Therefore the printed path evidence cannot establish a bad physical owner, and cannot distinguish empty module name from a producer-specific text semantic defect. A single source and a new cache (one miss, one store, one hit) also do not substantiate the previous equal-byte multi-owner cache collision.

Related existing reports: `hir_cache_equal_bytes_wrong_source_owner_2026-10-11.md`, `phase2_runner_cold_hir_mismatch_diagnostic_segfault_2026-10-11.md`, `windows_cold_hir_diagnostic_null_dereference_2026-10-11.md`; this occurrence is not assumed to be the same root cause. Existing component controls are `test/01_unit/compiler/cache/cold_hir_admitted_entry_seed_spec.spl` and `cold_hir_semantic_seed_v1_spec.spl`.

Next admissible evidence: run the independently retained P4 producer under the same normal source admission policy (host lane owns this attempt), or use an admitted current producer to isolate the module name and byte-prefix/equality predicates. No force stamp, no alternate source owner, no skipped receipt, no unqualified source fix. Do not retry the identical P3 gate.
