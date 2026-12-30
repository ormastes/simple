# LLM Feature DB Reference Integrity

- status: `pass`
- reason: `feature_db_references_exist`
- scope: `llm_feature_db_local_paths`
- required_gates: `all_referenced_paths_exist,stale_slang_generated_spec_paths_absent`
- blocked_gates: `none`
- primary_blocked_gate: `none`
- rows_checked: `22`
- paths_checked: `207`
- missing_count: `0`
- stale_slang_path_count: `0`
- surface_manifest: `build/llm_feature_db_reference_integrity/feature_db_reference_surface_manifest.tsv`
- surface_manifest_count: `2`
- surface_manifest_size: `240`
- surface_manifest_sha256: `0303885651f695f4768280f875c57a5105b25fdcb9808d2e5d226c66a24e0230`
- next_action: `feature DB LLM references are current`
- env: `build/llm_feature_db_reference_integrity/evidence.env`

This evidence verifies that LLM-related feature database rows reference existing local repository paths and that the known Slang generated-spec docs stay on their real `doc/06_spec/test/01_unit/...` locations.
