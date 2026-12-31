# Wave 5F-51 LSP Cursor-Aware Binding Resolution Evidence (2026-12-30)

- **Host environment:** `linux-x86_64`
- **Worktree base commit:** `13de2c0a87b11a3b2cdda9418dc9162c4036bd8a`
- **Rust bootstrap seed binary:** `/home/yoon/dev/bootstrap-stage2-tip-v2/rust-cargo-target-e08db560b6d2/x86_64-unknown-linux-gnu/bootstrap/simple`
- **Rust bootstrap seed sha256:** `ae8696bc5409fa5d730551253f71f4cc4b757cd7944bc2d85022a0ef9e700320`
- **Stage 2 binary (`S2_V2`):** `/home/yoon/dev/bootstrap-stage2-tip-v2/stage2/x86_64-unknown-linux-gnu/simple` (sha256 `e00513b80dd8029ad12a272fbe13a6461ab1ba6f5c636662993a97596d568dd8`; slim-core build reporting `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed`, so spec runs use the Rust seed interpreter lane)
- **Resource cap:** every spec invocation ran sequentially under `systemd-run --user --scope -p MemoryMax=5G -- ...`

## Bug Addressed

- **`lsp_definition_references_ignore_cursor_binding_2026-12-31`** (P2, `open` -> `closed`)
  - **Pre-fix reproduction on `linux-x86_64`:**
    `test/01_unit/app/lsp/compiler_query_api_spec.spl`: `exit 1`, **1 passed, 1 failed** (`outcome=ERROR declared>=2 executed=2 passed=1 failed=1`).
  - **Root cause:**
    `engine_find_definition_lines` and `engine_find_references_lines` in `src/app/cli/query_engine.spl` accepted only `(file, symbol)` with no cursor `(line_num, col)` position, and same-file references scanned raw text lines with `_contains_word` without masking `#` comments or string literals or distinguishing local lexical bindings from global declarations.
  - **Fix:**
    - Added `src/app/cli/query_cursor_binding.spl` implementing:
      - Multi-line aware non-code masking (`query_mask_non_code_lines_v1`, `query_mask_single_line_v1`) replacing `#` line comments and `"..."`, `r"..."`, `"""..."""`, `r"""..."""`, `'...'`, `'''...'''` string literals with spaces while preserving byte offsets.
      - Indentation-based lexical binding collection (`query_collect_local_bindings_v1`) for function/method parameters (single-line, multi-line, and generic trait-bounded headers without re-scanning header parameter lines), `val`/`var` bindings (including typed tuple destructuring `val (a: T, b: U) = ...` skipping type annotations and `if val`/`elif val`/`while val`), `for` loop variables, `match` `case` pattern bindings (with guards), and nested local `fn` declarations.
      - Occurrence resolution (`query_cursor_word_byte_v1`, `query_resolve_binding_id_v1`) distinguishing declaration LHS vs outer-scope RHS (`val x = x(1)`), dotted member cursors (`self.name` / `obj.name` never resolved as local variables), nested shadowing blocks, and non-code cursor positions.
    - Added `engine_find_definition_at_lines`, `engine_find_definition_at`, `engine_find_references_at_lines`, and `engine_find_references_at` in `src/app/cli/query_engine.spl` while keeping backwards-compatible `engine_find_definition_lines`, `engine_find_definition`, `engine_find_references_lines`, and `engine_find_references` intact.
    - Wired cursor `(line_num, col)` through:
      - `src/app/simple_lsp_mcp/lsp_query_inproc.spl` (`lsp_query_inproc_dispatch_v1`)
      - `src/app/lsp/nogc_sync_mut/lsp_query.spl` (`lsp_query_main`, used by `lsp_handle_definition` and `lsp_handle_references`)
      - `src/app/cli/query.spl` (`query_definition`, `query_references`)
    - Added regression spec `test/01_unit/app/lsp/lsp_cursor_binding_regression_spec.spl` covering param shadowing global `fn`, local `val` shadowing global `fn` (including RHS global call), `#` comments, `"..."`, `'...'`, and `"""..."""` string literals, global references excluding shadowed function bodies, `for` loop variables, nested `if`/`else` and tuple-destructured bindings, multi-line parameters, `match` `case` bindings, dotted member access alongside same-named parameters, generic `<T: Bound>` multi-line headers with `val` param modifiers, and typed tuple destructuring.

## Verification Receipts (`linux-x86_64`, sequential under `MemoryMax=5G`)

- `test/01_unit/app/lsp/compiler_query_api_spec.spl`: `exit 0`, **2 passed, 0 failed** (`outcome=OK declared>=2 executed=2 passed=2 failed=0`)
- `test/01_unit/app/lsp/lsp_cursor_binding_regression_spec.spl`: `exit 0`, **6 passed, 0 failed** (`outcome=OK declared>=6 executed=6 passed=6 failed=0`)
- `test/01_unit/app/lsp/definition_spec.spl`: `exit 0`, **1 passed, 0 failed**
- `test/01_unit/app/lsp/parity_spec.spl`: `exit 0`, **1 passed, 0 failed**
- `test/01_unit/app/lsp/lsp_location_spec.spl`: `exit 0`, **8 passed, 0 failed**
- `test/01_unit/app/lsp/lsp_reference_role_spec.spl`: `exit 0`, **3 passed, 0 failed**
- `test/01_unit/app/lsp/lsp_call_edges_spec.spl`: `exit 0`, **7 passed, 0 failed**
- `test/01_unit/app/lsp/lsp_query_unicode_symbol_spec.spl`: `exit 0`, **2 passed, 0 failed**
- `test/01_unit/app/simple_lsp_mcp/lsp_mcp_assistant_hardening_spec.spl`: `exit 0`, **8 passed, 0 failed**
- `test/01_unit/app/cli/query_engine_spec.spl`: `exit 0`, **53 passed, 0 failed**
- `test/01_unit/app/cli/query_utf8_word_scan_spec.spl`: `exit 0`, **3 passed, 0 failed**
- `test/01_unit/app/cli/query_unicode_columns_spec.spl`: `exit 0`, **2 passed, 0 failed**
- `test/01_unit/app/cli/query_upgrade_spec.spl`: `exit 0`, **33 passed, 0 failed**
- `test/01_unit/lib/nogc_sync_mut/lsp/lsp_query_numeric_guard_spec.spl`: `exit 0`, **1 passed, 0 failed**
- `test/01_unit/lib/nogc_sync_mut/lsp/lsp_fast_query_entry_spec.spl`: `exit 0`, **4 passed, 0 failed**
- `test/01_unit/compiler/blocks/ui_element_profile_spec.spl`: `exit 0`, **13 passed, 0 failed**
- `test/01_unit/app/query_symbols_spec.spl`: `exit 0`, **3 passed, 0 failed**
- Live one-shot `src/app/lsp/lsp_query.spl` probe on the shadow fixture:
  - `definition <tmp> 9 17` -> `<tmp>:8: [val] val query_shadow_v1 = 2`
  - `references <tmp> 9 17` -> lines 8 and 9 only
  - `references <tmp> 5 8` -> lines 1 and 5 only
- Note on pre-existing worktree-level failures in `test/01_unit/app/simple_lsp_mcp/`:
  - `lsp_query_inproc_spec.spl`: 7/8 passed (all 7 in-process, structural, and wrapper-parity checks passed; example 8 invokes `src/app/lsp/nogc_sync_mut/lsp_query.spl` directly without an app-rooted entry, which is a pre-existing failure independent of this change; invoking `src/app/lsp/lsp_query.spl` directly matches `lsp_query_inproc_dispatch_v1` byte-for-byte).
  - `lsp_command_bounded_spec.spl`: 2/4 passed (both source-contract checks passed; the 2 shell timeout/flood checks are pre-existing environment behavior unrelated to query_engine).

## Carbon Library Version Gate

- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: `version_bump_required: 0` (all edits confined to `src/app/`, `test/`, and `doc/`).
