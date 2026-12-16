# SCV Receipt Module Logical Name Normalization Prevention Spec

Prevention guard for `scv_receipt_module_surface_name_path_mismatch_2026_12_12`, verifying consistent dotted logical module name derivation across SCV snapshots, relative paths, Windows paths, and numbered compiler tiers.

## Scenarios
1. Confirms repo-relative and SCV snapshot paths produce the same logical module name (`compiler.hir.hir_lowering.module_surface`).
2. Confirms repeated numbered tier directories (`70.backend/backend/...`) and lexical `.`/`..` segments normalize cleanly.
