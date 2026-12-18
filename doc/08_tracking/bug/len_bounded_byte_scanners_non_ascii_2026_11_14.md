# len()-bounded byte scanners truncate non-ASCII text (2026-11-14)

Status: verification_pending (2026-12-17 — caller migration complete, 39 classified baseline rows; deployed native/stdio verification pending under TODO 1267). Severity: P2. Owner area: lib/app/compiler callers.

## Finding
The seed is NOT inconsistent with pure Simple here. The owner decision of
2026-11-07 (doc/05_design/language/text/text_len_counts_characters_2026-11-07.md,
quick reference "Length and slicing units") fixes the units: `len()`, `s[i]`,
`s[a:b]` = code points; `byte_len`, `byte_at`, `substring`, `slice`,
`index_of`, `char_code_at` = UTF-8 byte offsets. Seed interpreter
(interpreter_method/string.rs), JIT/runtime (db56bd08e19) and pure-Simple MIR
(4183b795175) follow it. The defect class is CALLERS that bound a byte scan
with `len()` (PR #9034 llm_caret json_helpers/redact; this PR: lsp_json x3).

## Gate gap
scripts/check/check-text-len-unit-mix.shs flags `byte_len()` + `s[...]` mixes and
`X.len()` widths reaching byte calls, but NOT a function that never calls
`byte_len()` and bounds `substring`/`byte_at` with `len()` - the #9034 shape.

## Census (heuristic: same receiver has .len() and .substring/.byte_at/.char_code_at, no .byte_len())
1003 function/receiver hits in src/lib, src/app, src/compiler. Many are ASCII-only
inputs (paths, identifiers) and harmless; JSON/SDN/LSP/protocol readers are real.
High-risk subset (json/sdn/lexer/escape/base64/redact/token/parse in path or name):

- src/app/bootstrap_builder/parser_qualification_parent_cache.spl:13 fn parser_qualification_source_fingerprint_v1 recv=value
- src/app/bootstrap_builder/parser_qualification_parent_cache.spl:23 pub fn parser_qualification_parent_cache_v1 recv=raw
- src/app/ci/pipeline_runner.spl:317 fn canonical_runtime_token recv=value
- src/app/cli/query_ast_query.spl:56 fn _parse_ast_pattern recv=rest
- src/app/cli/query_commands.spl:399 fn query_semantic_tokens recv=line
- src/app/cli/query_diagnostics.spl:268 fn _collect_check_output_diagnostics_json_clean recv=clean_output
- src/app/cli/query_helpers.spl:95 fn _classify_token recv=line
- src/app/cli/query_helpers.spl:95 fn _classify_token recv=word
- src/app/cli/query_tokens.spl:18 fn query_semantic_tokens recv=line
- src/app/cli/query_tokens.spl:148 fn query_inlay_hints recv=trimmed
- src/app/cli/query_tokens.spl:148 fn query_inlay_hints recv=after_name
- src/app/cli/query_tokens.spl:239 fn _emit_param_hints_for_line recv=line
- src/app/cli/query_tokens.spl:283 fn _extract_call_arg_positions recv=line
- src/app/cli/query_tokens.spl:326 fn _skip_whitespace recv=line
- src/app/cli/query_tokens.spl:336 fn _get_arg_text_at recv=line
- src/app/cli_debug/_DebugCommands/session_and_backend.spl:63 fn extract_json_field recv=after
- src/app/cli_debug/_DebugCommands/session_and_backend.spl:63 fn extract_json_field recv=content
- src/app/compile/c_helpers.spl:123 fn parse_fn_signature recv=without_fn
- src/app/compile/c_helpers.spl:415 fn parse_method_signature recv=without_prefix
- src/app/desugar/lazy_proxy_gen.spl:195 fn parse_proxy_annotation recv=trimmed
- src/app/doc/public_check/export_parser.spl:36 fn parse_export_list recv=name
- src/app/doc/public_check/export_parser.spl:91 fn parse_export_statements recv=trimmed
- src/app/isa_registry/parser.spl:19 fn check_id recv=value
- src/app/isa_registry/parser.spl:27 fn check_digest recv=value
- src/app/isa_registry/parser.spl:116 fn peek recv=ch
- src/app/isa_registry/parser.spl:116 fn peek recv=self.source
- src/app/jupyter_kernel/protocol.spl:71 fn extract_field_raw recv=json
- src/app/llm_caret/claude_api.spl:44 fn _extract_json_string recv=rest
- src/app/llm_caret/claude_api.spl:69 fn _extract_json_value recv=trimmed
- src/app/llm_caret/claude_full/bridge/jwtUtils.spl:288 fn parseLeadingInt recv=value
- src/app/llm_caret/claude_full/bridge/workSecret.spl:110 fn parseSafeInteger recv=value
- src/app/llm_caret/cs_container.spl:134 fn _cs_container_token recv=value
- src/app/llm_caret/messaging/adapter/server/primitive_dispatch.spl:27 fn primitive_http_text recv=json
- src/app/llm_caret/messaging/adapter/server/primitive_dispatch.spl:42 fn primitive_http_i64 recv=json
- src/app/llm_caret/messaging/mcp/protocol.spl:84 fn arg_text recv=json
- src/app/llm_caret/messaging/mcp/protocol.spl:102 fn arg_i64 recv=json
- src/app/llm_caret/openai_api.spl:44 fn _extract_json_string recv=rest
- src/app/llm_caret/openai_api.spl:69 fn _extract_json_value recv=trimmed
- src/app/llm_caret/redact.spl:198 fn _match_env_assignment recv=s
- src/app/llm_caret/redact.spl:241 fn _redact_ascii_run recv=text_in
- src/app/llm_caret/server.spl:58 fn _extract_json_string recv=rest
- src/app/llm_caret/session.spl:79 fn _extract_object_at recv=json
- src/app/llm_caret/session.spl:109 fn _extract_json_string recv=rest
- src/app/llm_caret/session.spl:132 fn _extract_json_int recv=after
- src/app/llm_caret/session.spl:183 fn parse_messages_array recv=json
- src/app/llm_caret/tools.spl:100 fn _json_get_str recv=rest
- src/app/llm_caret/tools.spl:126 fn _json_get_int recv=after
- src/app/llm_caret/tools.spl:536 fn _extract_object_at recv=json
- src/app/llm_caret/tools.spl:584 fn parse_tool_use_blocks recv=src
- src/app/llm_caret/tools.spl:612 fn parse_tool_use_tags recv=content
- src/app/mcp/main_lazy_json.spl:14 fn first_n_chars recv=s
- src/app/mcpgdb/json_helpers.spl:65 fn extract_string_field_with_pattern recv=json
- src/app/mcpgdb/json_helpers.spl:85 fn extract_field_raw recv=json
- src/app/protocol/framing.spl:47 fn frame_parse_decimal recv=s
- src/app/scv/db/github_provider.spl:95 fn db_github_json_depth recv=body
- src/app/search/render_adapter.spl:260 fn highlight_html recv=escaped_content
- src/app/spipe/model/canonical.spl:68 fn _json_escape recv=s
- src/app/test_dep_graph_shared.spl:317 fn dep_graph_unescape_text recv=s
- src/app/ui/renderdoc_diff/jsonflat.spl:148 fn json_pair_has_prefix recv=path
- src/app/verify/tooling_gate.spl:153 fn parse_git_status_output recv=line
- src/app/wm_compare/electron_geometry_compare.spl:39 fn _geometry_json_i32_after recv=rest
- src/app/wm_compare/graphical_backend_equality.spl:101 fn _parse_component_kind recv=component
- src/app/wm_compare/graphical_backend_equality.spl:107 fn _parse_component_name recv=component
- src/app/wm_compare/site_corpus_compat.spl:421 fn _json_number_after recv=rest
- src/app/wm_compare/site_corpus_layout_report.spl:325 fn _chrome_canvas_widths_sdn recv=width_rest
- src/app/wm_compare/site_corpus_layout_report.spl:325 fn _chrome_canvas_widths_sdn recv=section
- src/compiler/00.common/cache/phase_compatibility_manifest.spl:216 fn phase_compatibility_token_v1 recv=frame
- src/compiler/00.common/cache/reverse_reference_key.spl:133 fn reverse_reference_parse_text_token_v1 recv=frame
- src/compiler/00.common/cache/reverse_reference_key.spl:149 fn reverse_reference_parse_nat_token_v1 recv=frame
- src/compiler/00.common/cache/reverse_reference_key.spl:161 fn reverse_reference_parse_field_text_v1 recv=frame
- src/compiler/00.common/cache/reverse_reference_key.spl:168 fn reverse_reference_parse_field_nat_v1 recv=frame
- src/compiler/00.common/cache_contract/hir_cache_envelope_reader_v1.spl:63 pub fn hir_cache_envelope_parse recv=checksum_line
- src/compiler/10.frontend/cache_artifact/generic_tldr_projector.spl:95 fn _parse_type recv=s
- src/compiler/10.frontend/cache_artifact/macro_source_from_parse_v1.spl:166 fn _indent_of recv=line
- src/compiler/10.frontend/cache_artifact/macro_source_from_parse_v1.spl:175 fn _header_params recv=inner
- src/compiler/10.frontend/core/_ParserPrimary/asm_match_suffix.spl:156 fn parse_int_text recv=txt
- src/compiler/10.frontend/core/_ParserStmt/match_type_pattern.spl:34 fn parser_type_pattern_name_is_type recv=name
- src/compiler/10.frontend/core/parser_preprocessor.spl:390 fn _pp_leading_ws recv=line
- src/compiler/10.frontend/effect_registry.spl:118 fn effect_parse_budget recv=raw
- src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl:83 fn _shared_parse_payload_has_host_path_v1 recv=normalized
- src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl:92 fn _shared_parse_absolute_v1 recv=normalized
- src/compiler/35.semantics/lint/concurrency_api_misuse.spl:103 fn _cam_is_token recv=line
- src/compiler/70.backend/backend/llvm_version.spl:46 fn parse_llvm_version recv=cleaned
- src/compiler/70.backend/linker/riscv_arch_attributes.spl:38 fn riscv_isa_parse recv=token
- src/compiler/80.driver/cache/module_tldr_sections_v1.spl:127 pub fn module_tldr_sections_parse_v1 recv=rest
- src/compiler/80.driver/driver_build/go_to_end.spl:208 pub fn go_to_end_sdn_quote_v1 recv=value
- src/compiler/80.driver/driver_build/managed_parse_qualification.spl:83 fn managed_parse_qualification_evidence_v2 recv=value.worker_path
- src/compiler/80.driver/driver_build/native_staged_codegen.spl:109 pub fn native_staged_codegen_batch_parse_v1 recv=raw
- src/compiler/80.driver/driver_compile_vhdl_source_map.spl:506 fn _json_escape recv=value
- src/compiler/80.driver/driver_compile_vhdl_source_map.spl:653 fn _extract_json_field_i64 recv=tail
- src/compiler/80.driver/driver_hir_cache.spl:1208 fn _hir_cache_token recv=t
- src/compiler/80.driver/driver_managed_parse_group_main.spl:11 fn managed_parse_group_worker_main_v1 recv=name
- src/compiler/80.driver/driver_vhdl_artifacts.spl:620 fn vhdl_artifact_json_escape recv=value
- src/compiler/90.tools/duplicate_check/ollama_client.spl:80 fn parse_first_float_array recv=json
- src/compiler/90.tools/duplicate_check/ollama_client.spl:111 fn parse_float_array_from recv=json
- src/compiler/90.tools/leak_check/growth_runner.spl:20 fn _extract_numeric_token recv=trimmed
- src/compiler/90.tools/leak_check/internal_runner.spl:15 fn parse_mem_available_kb recv=after
- src/compiler/90.tools/leak_check/parser.spl:140 fn extract_number_before recv=before
- src/compiler/90.tools/leak_check/parser.spl:168 fn extract_number_after recv=trimmed
- src/compiler/90.tools/leak_check/static_runner.spl:72 fn parse_function_name recv=after
- src/compiler/90.tools/lint/_LintMain/os_freestanding_lints.spl:28 fn _fsk_trailing_ident_token recv=s
- src/compiler/90.tools/lint/_LintMain/os_freestanding_lints.spl:43 fn _fsk_leading_ident_token recv=s
- src/lib/blink/css_parser/selector.spl:108 fn str_split_char recv=s
- src/lib/blink/css_parser/selector.spl:122 fn str_trim recv=s
- src/lib/blink/css_parser/selector.spl:180 fn parse_compound recv=attr_name
- src/lib/blink/css_parser/selector.spl:180 fn parse_compound recv=raw
- src/lib/blink/css_parser/selector.spl:258 fn parse_selector recv=selector_text
- src/lib/blink/html_parser/tokenizer.spl:59 fn tokenize_html recv=html
- src/lib/common/config_core/schema.spl:201 pub fn config_parse_int recv=s
- src/lib/common/contracts/container/bound_intent_v2.spl:13 fn intent_token_v2 recv=value
- src/lib/common/contracts/container/host_capability_sdn_v1.spl:33 fn _decode_v1 recv=value
- src/lib/common/convert.spl:142 fn parse_positive_i64_exact_or_zero recv=value
- src/lib/common/css/length.spl:195 fn _tokenize recv=src
- src/lib/common/encoding/font_cldr_rank.spl:120 fn _cldr_parse_positive_i64 recv=raw
- src/lib/common/encoding/font_cldr_rank.spl:136 fn _cldr_parse_percent_micros recv=raw
- src/lib/common/encoding/font_cldr_rank.spl:191 fn _cldr_first_token recv=value
- src/lib/common/sdn/structural_inline_lexer_v2.spl:44 fn _inline_tokens_v2 recv=source
- src/lib/common/sdn/value.spl:251 fn _sdn_index recv=key
- src/lib/common/search/query_exec.spl:149 fn _json_quote recv=s
- src/lib/common/structural/hal_provider/config.spl:91 fn _hal_parse_enabled recv=value
- src/lib/common/structural/hal_provider/config.spl:112 fn hal_runtime_config_parse_v1 recv=source
- src/lib/common/text.spl:44 fn escape_json recv=ch
- src/lib/common/ui/theme_sync_sdn.spl:401 fn _split_kv recv=line
- src/lib/common/web/browser_renderer_protocol.spl:2137 fn _browser_renderer_base64_decoded_length recv=value
- src/lib/editor/view/md_editing.spl:801 fn _md_parse_i64 recv=raw
- src/lib/gc_async_mut/gpu/browser_engine/chrome_webgpu_draw_evidence.spl:45 fn _json_i64 recv=token
- src/lib/gc_async_mut/gpu/browser_engine/chrome_webgpu_draw_evidence.spl:69 fn _parse_i32_token recv=t
- src/lib/gc_async_mut/gpu/browser_engine/html_tokenizer.spl:570 fn _named_reference_text_less recv=left
- src/lib/gc_async_mut/gpu/browser_engine/html_tokenizer.spl:570 fn _named_reference_text_less recv=right
- src/lib/gc_async_mut/gpu/browser_engine/security/origin_policy.spl:60 fn _parse_port recv=raw
- src/lib/gc_async_mut/gpu/browser_engine/security/origin_policy.spl:98 fn _is_scheme_token recv=scheme
- src/lib/gc_async_mut/gpu/browser_engine/security/origin_policy.spl:112 fn _is_host_token recv=host
- src/lib/gc_async_mut/gpu/browser_engine/simple_web_fractional_box_resolver.spl:135 fn _web_fractional_rotate_translate recv=rotation_token
- src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core_selectors.spl:905 fn parse_selector_part recv=sel
- src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_foundation.spl:2267 fn css_timing_shorthand_tokens recv=raw
- src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_style.spl:726 fn parse_font_shorthand_family recv=s
- src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_style.spl:790 fn parse_float_to_255 recv=t
- src/lib/gc_async_mut/gpu/browser_engine/style/custom_properties.spl:277 pub fn parse_var_function recv=value
- src/lib/nogc_async_mut/container/providers/linux/engine_policy_v1.spl:161 fn _engine_json_depth_v1 recv=source
- src/lib/nogc_async_mut/container/providers/linux/oci_runtime_v1.spl:2079 fn _safe_token recv=value
- src/lib/nogc_async_mut/container/providers/windows/docker_engine_codec_v3.spl:464 pub fn windows_engine_http_parse_v3 recv=status_line
- src/lib/nogc_async_mut/debug/remote/protocol/gdb_mi_parser.spl:228 static fn unescape_mi_string recv=raw
- src/lib/nogc_async_mut/df/df_io.spl:113 fn parse_csv_f64 recv=value
- src/lib/nogc_async_mut/df/df_io.spl:166 fn parse_iso_date_days recv=value
- src/lib/nogc_async_mut/llm/json_helpers.spl:111 fn extract_json_string recv=rest
- src/lib/nogc_async_mut/llm/json_helpers.spl:138 fn extract_json_value recv=trimmed
- src/lib/nogc_async_mut/mcp/helpers.spl:104 fn extract_json_string_v2 recv=after_colon
- src/lib/nogc_async_mut/mcp/main_lazy_json.spl:78 fn extract_field_raw recv=rest
- src/lib/nogc_async_mut/mcp/main_lazy_json.spl:78 fn extract_field_raw recv=json
- src/lib/nogc_async_mut/mcp/main_lazy_json.spl:209 fn summarize_json_shape recv=inner
- src/lib/nogc_async_mut/mcp/main_lazy_json.spl:272 fn make_tool_result recv=result
- src/lib/nogc_async_mut/mcp/main_lazy_json.spl:285 fn make_tool_error recv=result
- src/lib/nogc_async_mut/mcp/resource_utils.spl:37 pub fn extract_json_string recv=json
- src/lib/nogc_async_mut/mcp/resource_utils.spl:69 pub fn extract_json_int recv=json
- src/lib/nogc_async_mut/mcp/resource_utils.spl:99 fn extract_json_float recv=json
- src/lib/nogc_async_mut/mcp/resource_utils.spl:128 pub fn extract_json_array recv=array_str
- src/lib/nogc_async_mut/mcp/resource_utils.spl:128 pub fn extract_json_array recv=json
- src/lib/nogc_async_mut/package/semver_old.spl:59 fn parse_int_component recv=s
- src/lib/nogc_async_mut/sosix/host_facade.spl:324 fn _parse_pct recv=frac
- src/lib/nogc_async_mut_noalloc/qemu/debug_boot_runner.spl:618 fn parse_hex_value_u64 recv=clean
- src/lib/nogc_sync_mut/composition/abi_digest.spl:43 fn simple_abi_digest_parse_hex_v1 recv=hex
- src/lib/nogc_sync_mut/container_session/podman_session_v1.spl:60 pub fn podman_session_token_valid_v1 recv=value
- src/lib/nogc_sync_mut/database/csm_seal.spl:117 fn csm_parse_tag recv=tag
- src/lib/nogc_sync_mut/database/csm_seal.spl:117 fn csm_parse_tag recv=stem
- src/lib/nogc_sync_mut/database/pure_sql/_PureDatabase/row_value_helpers.spl:224 fn _pdb_decimal_parse_strict recv=value
- src/lib/nogc_sync_mut/database/vector/codec.spl:38 fn _parse_vector_f64 recv=s
- src/lib/nogc_sync_mut/df/df_io.spl:113 fn parse_csv_f64 recv=value
- src/lib/nogc_sync_mut/df/df_io.spl:166 fn parse_iso_date_days recv=value
- src/lib/nogc_sync_mut/game2d/audio/sound_asset_sdn.spl:307 fn _parse_pattern_track recv=steps
- src/lib/nogc_sync_mut/js/engine/runtime.spl:285 static fn create recv=package_json
- src/lib/nogc_sync_mut/mcp_sdk/core/json.spl:299 fn extract_field_raw recv=json
- src/lib/nogc_sync_mut/notebook/magics.spl:68 fn parse_uint_arg recv=t
- src/lib/nogc_sync_mut/rt_hal/virtual_device.spl:87 fn _parse_num recv=s
- src/lib/nogc_sync_mut/rt_hal/virtual_device.spl:101 fn _parse_dec recv=s
- src/lib/nogc_sync_mut/text_layout/font_rasterizer.spl:241 fn _vector_font_parse_i64_decimal recv=raw
- src/lib/nogc_sync_mut/ui/theme_package.spl:944 fn _parse_decimal_i64 recv=trimmed

## Options for the class
1. Migrate callers per file (byte_len bounds) in small PRs, highest-risk first.
2. Extend the unit-mix gate with Rule 3 (len()-bounded byte op, no byte_len)
   as a baselined ratchet so new instances fail at push.
Recommendation: 2 first (stops growth), then 1 by risk.

Spec: test/01_unit/lib/text/text_unit_parity_scanner_spec.spl

## Progress (2026-11-14)
- Gate: rule 4 added to scripts/check/check-text-len-unit-mix.shs (function with
  no byte_len() bounding substring/byte_at/char_code_at by the receiver's len()),
  ratcheted by scripts/check/text_len_bounded_byte_scan_baseline.txt (952 rows;
  new and stale rows FAIL). --selftest: 10 fixtures.
- Fixed with red-first specs: nogc_async_mut gdb_mi_parser unescape_mi_string,
  engine_policy_v1 _engine_json_depth_v1.
- Not a defect (verified): sdn/value.spl _sdn_index (any non-ASCII byte is
  reached before the len() bound and rejected), structural_inline_lexer_v2
  (caller rejects non-ASCII before lexing).

## 2026-12-08 ARM64 verification

- **Status:** `open` (caller migration ongoing; Rule 4 ratchet active).
- `scripts/check/text_len_bounded_byte_scan_baseline.txt`: **779** baselined rows remaining (down from 952).
- `test/01_unit/lib/text/text_unit_parity_scanner_spec.spl` (`--mode=interpreter`): **3/3 PASS** (`outcome=OK`).
- `test/01_unit/compiler/lint/text_len_byte_offset_nonascii_spec.spl` (`--mode=interpreter`): **4/4 PASS** (`outcome=OK`).
- `scripts/check/check-text-len-unit-mix.shs --selftest`: selftest fixtures OK (20 unsafe typed-binding, 17 struct-field receiver, 4 named-field pattern fixtures).

## 2026-12-08 High-Risk JSON/MCP/Text Caller Migration (work/goal-fix-p2-strbrace-nonascii-20261208)

- **Migrated 13 high-risk JSON/MCP/LLM/text scanners to byte-consistent (`byte_len()`, `byte_at()`, `substring()`) scanning:**
  - `src/lib/common/text.spl` (`trim`, `is_empty`, `not_empty`, `contains`)
  - `src/lib/nogc_sync_mut/mcp_sdk/core/json.spl` (`find_sub`, `skip_ws`, `read_string_end`, `read_nested_end`, `extract_field_raw`, `extract_field`, `extract_json_string`, `extract_json_value`, `extract_nested_string`, `extract_arguments_dict`)
  - `src/lib/nogc_sync_mut/mcp_sdk/server/app.spl` (`app_find`, `app_extract_after`, `app_extract_str`, `app_extract_id`, `app_extract_obj`)
  - `src/lib/nogc_async_mut/mcp/main_lazy_json.spl` (`extract_field`, `extract_field_raw`, `extract_nested_raw`, `summarize_json_shape`)
  - `src/lib/nogc_async_mut/mcp/helpers.spl` (`extract_json_string_v2`, `extract_json_value`, `extract_nested_string`, `extract_arguments_dict`, `extract_arg`)
  - `src/lib/nogc_async_mut/mcp/resource_utils.spl` (`extract_json_string`, `extract_json_int`, `extract_json_float`, `extract_json_array`)
  - `src/lib/nogc_async_mut/llm/json_helpers.spl` (`extract_json_string`, `extract_json_value`, `extract_nested_string`)
  - `src/app/llm_caret/claude_api.spl`, `src/app/llm_caret/openai_api.spl`, `src/app/llm_caret/server.spl`, `src/app/llm_caret/session.spl`
  - `src/app/jupyter_kernel/protocol.spl`, `src/app/mcpgdb/json_helpers.spl`
- **Baselines updated:** removed 29 cleared rows from `scripts/check/text_len_bounded_byte_scan_baseline.txt` (**779 -> 750**) and 14 cleared rows from `scripts/check/text_len_unit_mix_baseline.txt` (**723 -> 709**); `check-text-len-unit-mix.shs` reports 0 new and 0 stale hits across all 13 modified files (289 functions checked).
- **Verified (`--mode=interpreter`):**
  - `test/01_unit/lib/text/non_ascii_mcp_sdk_scanners_spec.spl`: **3/3 PASS**
  - `test/01_unit/lib/text/non_ascii_mcp_lazy_session_scanners_spec.spl`: **3/3 PASS**
  - `test/01_unit/lib/text/text_unit_parity_scanner_spec.spl`: **3/3 PASS**
  - `test/01_unit/compiler/lint/text_len_byte_offset_nonascii_spec.spl`: **4/4 PASS**
  - `test/01_unit/app/mcp_unit/mcp_jsonrpc_spec.spl`: **23/23 PASS**
  - `test/01_unit/app/llm_caret/session_spec.spl`: **10/10 PASS**
  - `test/01_unit/app/llm_caret/claude_api_spec.spl`: **23/23 PASS**
  - `test/01_unit/app/llm_caret/openai_api_spec.spl`: **21/21 PASS**

## 2026-12-09 Wave N+6 Wire/JSON/Protocol/Twin Caller Migration (`work/goal-w6-p2-scanner-json-ssp-20261209`)

- **Migrated 20 disjoint wire/JSON/LSP/MCP/protocol/CLI/twin files to byte-consistent (`byte_len()`, `byte_at()`, `substring()`/`slice()`) scanning:**
  - `src/lib/common/str_pure_twins.spl` (`twin_remove_prefix`, `twin_remove_suffix`, `twin_trim_start_matches`, `twin_trim_end_matches`, `twin_pad_char`, `twin_zfill`, `twin_repeat`, `twin_squeeze`, `twin_replace_first`, `twin_find_all`, `twin_partition`, `twin_rpartition`)
  - `src/lib/common/ui/patch_wire.spl` (`_extract_text_field`, `_extract_nested_text_field`, `_find_from`) and `src/lib/common/ui/snapshot_wire.spl` (`_sw_extract_num`, `_sw_extract_str`)
  - `src/lib/nogc_sync_mut/lsp/lsp_json.spl`, `src/lib/nogc_async_mut/lsp/lsp_json.spl`, `src/lib/gc_async_mut/lsp/lsp_json.spl` (`extract_field`, `extract_field_raw`, `extract_nested`, `extract_nested_raw`)
  - `src/lib/nogc_async_mut/mcp/fileio_json.spl` (`extract_json_string_v2`, `extract_json_value`, `parse_params_json`)
  - `src/lib/nogc_sync_mut/mcp_sdk/core/jsonrpc.spl` (`jsonrpc_parse_params`, `jsonrpc_error_code`, `jsonrpc_error_message`)
  - `src/app/toolingd/protocol_adapters/framing.spl` (`_decimal`, `tooling_edge_decode_frame_v1`, `tooling_edge_encode_frame_v1`) and `src/app/protocol/framing.spl` (`frame_parse_decimal`)
  - `src/app/cli/query_diagnostics.spl` (`_count_check_output_diagnostics_clean`, `_collect_check_output_diagnostics_json_clean`, `_extract_query_check_diagnostics`, `query_check_line_to_diagnostic_v1`, `_strip_diag_severity_prefix`) + `test/01_unit/app/cli/query_check_output_line_cursor_spec.spl`
  - `src/app/cli_debug/_DebugCommands/session_and_backend.spl` (`extract_json_field`)
  - `src/app/llm_caret/tools.spl` (`_json_get_int`, `_extract_object_at`, `_rfind_brace`, `_extract_input_object`, `parse_tool_use_blocks`, `parse_tool_use_tags`)
  - `src/app/llm_caret/messaging/adapter/server/primitive_dispatch.spl` (`primitive_http_find`, `primitive_http_text`, `primitive_http_i64`, `primitive_http_query_i64`) and `src/app/llm_caret/messaging/mcp/protocol.spl` (`write_message`, `find_text`, `arg_text`, `arg_i64`)
  - `src/app/llm_dashboard/data/jsonl_parser.spl` (`json_str`, `json_obj`) and `src/app/llm_dashboard/collectors/schedule_collector.spl` (`_extract_field`)
  - `src/app/scv/db/github_provider.spl` (`db_github_safe_component`, `db_github_decimal`, `db_github_source_validate`, `db_github_json_depth`, `db_github_response`, `db_github_oid_valid`)
  - `src/app/test_dep_graph_shared.spl` (`dep_graph_unescape_text`), `src/app/lint/render_adapter.spl` (`extract_message`), and `src/compiler/90.tools/duplicate_check/ollama_client.spl` (`parse_first_float_array`, `parse_float_array_from`)
- **Baselines pruned:** removed 24 cleared rows from `scripts/check/text_len_bounded_byte_scan_baseline.txt` (**750 -> 726**) and 29 cleared rows from `scripts/check/text_len_unit_mix_baseline.txt` (**708 -> 679**); `check-text-len-unit-mix.shs` reports 0 new and 0 remaining hits across all 20 modified files (431 functions checked).
- **Verified (`--mode=interpreter`):**
  - `test/01_unit/lib/text/non_ascii_wire_and_protocol_scanners_spec.spl`: **4/4 PASS** (new regression spec)
  - `test/01_unit/lib/text/non_ascii_mcp_sdk_scanners_spec.spl`: **3/3 PASS**
  - `test/01_unit/lib/text/text_unit_parity_scanner_spec.spl`: **3/3 PASS**
  - `test/01_unit/app/cli/query_diagnostics_spec.spl`: **15/15 PASS**
  - `test/01_unit/app/cli/query_check_output_line_cursor_spec.spl`: **2/2 PASS**
  - `test/01_unit/app/mcp_unit/mcp_jsonrpc_spec.spl`: **23/23 PASS**
  - `test/01_unit/app/mcp/fileio_main_spec.spl`: **34/34 PASS**
  - `test/01_unit/app/llm_caret/tools_spec.spl`: **52/52 PASS**
  - `test/01_unit/app/svim/toolingd_adapter_spec.spl`: **6/6 PASS**
  - `test/01_unit/app/protocol/jsonrpc_framing_spec.spl`: **26/26 PASS**
  - `test/01_unit/app/scv/github_provider_spec.spl`: **9/9 PASS**
  - `test/01_unit/app/duplicate_check/semantic_spec.spl`: **41/41 PASS**
  - `test/01_unit/app/lsp_handlers_spec.spl`: **8/8 PASS**

## 2026-12-11 Batch 7 Parser/Codec/Protocol/Path Migration (`work/rel100-ss6-lenscan2-20261211`, release/1.0.0)

- **Migrated 42 len()-bounded scanners in 28 files** to `byte_len()` / `byte_at()` / `substring()`:
  - protocol: `debug/{nogc_sync_mut,nogc_async_mut}/remote/protocol/gdb_rsp` (`compute_checksum`, `_hex_to_i32`),
    `mcpgdb/resident_mi_v1` (`resident_mi_quote_v1`, `resident_mi_record_v1`, `resident_newline_v1`, `resident_take_line_v1`),
    `stomp/message` (`encode_stomp_header_value`), `stomp/utilities` (`count_frames`), `http_server/tls_server`
    (`alpn_from_extension_hex`), `contracts/mux/wire_primitives_v1` (`mux_wire_decode_u64_v1`), `structural/wire` (`wire_magic`),
    `ui.ipc/protocol` (`_hex4_to_int`), `web/browser_session_url` (hostname / port / scheme scanners)
  - codec / parser: `{nogc_sync_mut,nogc_async_mut}/df/df_io` (`csv_has_decimal`, `parse_csv_f64`, `parse_iso_date_days`),
    `database/vector/codec` (`_parse_vector_f64`), `config_core/schema` (`config_parse_int`, `config_is_int_text`, `config_is_f64_text`),
    `convert` (`parse_positive_i64_exact_or_zero`), `package/semver_old` (`parse_int_component`),
    `{nogc_sync_mut,nogc_async_mut}/env/variables` (`expand_var`), `contracts/container/host_capability_sdn_v1` (`_decode_v1`),
    hex decoders in `spipe/model/uid`, `js/node/buffer_module`, `composition/abi_digest`,
    `llm_caret/claude_full/bridge` (`parseLeadingInt`, `parseSafeInteger`, `trimTrailingSlashes` x2)
  - path: `oci/descriptor_v1` (`oci_layer_whiteout_target_v1`), `orchestration/resource_v1` (`resource_envelope_path`),
    `ui/renderdoc_diff/jsonflat` (`json_pair_has_prefix`)
- **Seed finding:** on the tracked `bin/simple.exe`, `char_code_at(i)` is character-indexed (`"h\u{e9}llo".char_code_at(2)` = 108),
  so `len()` + `char_code_at` loops were moved to `byte_len()` + `byte_at()`, never to `byte_len()` + `char_code_at()`.
- **Baselines pruned:** exactly the rows `check-text-len-unit-mix.shs --changed origin/release/1.0.0..HEAD src/lib src/app` reported
  stale — 42 from `text_len_bounded_byte_scan_baseline.txt` (**646 -> 604**) and 3 from `text_len_unit_mix_baseline.txt`
  (**642 -> 639**). Re-run: `PASS — 28 touched file(s) checked, ... 0 new, 0 stale`.
- **Regression spec:** `test/01_unit/lib/text/non_ascii_parser_codec_scanners_spec.spl` uses the built-in describe/it (no
  `use std.spec.*`, which does not load on the seed). `bin/simple.exe run` before the fix: 0/3 (checksum `e9` vs `6c`, whiteout
  target cut to `etc/caf\xC3`, envelope cut to `caf\xC3`); after: **3/3 PASS**.
- Remains open with 604 baselined rows.

## 2026-12-11 Batch 8 Network/Auth/Protocol/Validator Migration (`work/rel100-ss6-lenscan3-20261211`, release/1.0.0)

- **Migrated 58 len()-bounded scanners in 42 files** to `byte_len()` / `byte_at()` / `substring()`:
  - auth / signature / constant-time: `tls/validation` (`constant_time_compare`), `structural/transfer/process_frame_auth`
    (`process_transfer_auth_tag_matches`), `llm_caret/messaging/application/enrollment` (`enrollment_constant_match` — byte
    compare; before, `"caf\u{e9}"` matched `"caf\u{e8}"`), `{app/llm_caret/workbench,lib/daemon_sdk}/distributed_grant_verification_v2`
    (`distributed_signature_bytes_v2` — signed bytes were a char-count prefix of the message), `trust/script_signature`
    (`script_signature_verify` sig/auth hex), `structural/digest/hash256` (`hash256_hex_valid`, `hash256_byte`),
    `llm_dashboard/web_login` (`_auth_username_valid`)
  - network / protocol: `udp_utils` (`calculate_datagram_checksum`, `create_fragment`), `ldap/build` (`ldap_text_bytes` — now the
    UTF-8 bytes, not `char_code_at().to_u8()`), `io/windows_tcp` (`_tcp_decimal`), `web/browser_session_context`
    (`_browser_csp_port_valid`), `simple_web_server/cli` (`hosted_web_listen_port`), `mcpgdb/backend_common`
    (`find_lsp_message_for_id` — Content-Length is bytes), `mcpgdb/windows_gdb_v1` (`wg_number_v1`, `wg_register_v1`),
    `mcpgdb/console_admission_v1` (`console_admission_v1_validate`), `mcp/nogc_async_mut/lazy_protocol_{io,schemas}`
    (`make_init_response`, `make_tool_schema`), `endpoint_policy_v1` (`cidr_digits_v1`)
  - remote / shell / git input: `scv/db/git_candidate` (`_db_candidate_remote_allowed`), `scv/db/git_settlement_transport`
    (`_db_git_remote_allowed`; `remote[19:]` -> `remote.substring(19)`), `debug/remote/protocol/trace32` (`shell_quote`),
    `verify/tooling_gate` (`parse_git_status_output`), `traceability/snapshot/{git_tree,push_refs}` (oid validators),
    `scv/gateway_{config,draft_store}_v1`
  - parsers / file formats: `sdn/structural_inline_lexer_v2` (`_inline_tokens_v2`), `js/engine/runtime` (`_node_package_json_main`),
    `js/engine/interpreter_native` (`_native_webassembly_normalize_hex`), `browser_engine/html_tokenizer`
    (`_named_reference_text_less`), `ndarray/ndarray_generators` (`array_from_csv_text`), `fs_driver/fat32_format`
    (`_fat32_put_text`), `plugin/registry` (`_plugin_manifest_named_blocks`), `io/windows_image_owner` (`windows_image_decode`)
  - container / process validators: `oci/{workload_v1,descriptor_v1}`, `linux/oci_runtime_v1` (`_safe_token`),
    `container_session/podman_session_v1` (4 validators), `contracts/container/exec_v3` (`exec_name_v3`, `exec_path_v3`),
    `io/process_ops` (`process_environment_key_valid_v1`), `io/windows_process_owner` (`windows_process_request_valid_v1`;
    `assignment[0:separator]` -> `substring`)
- **Deliberately not migrated this batch:** `mcp/main_dispatch` `_extract_result_text` (its finder `_mcp_disp_find` is char-sliced
  and shared), `shell/shebang_script` `shebang_msys_quoted_word` and `llm_caret/redact` (mix `s[i]` char indexing throughout),
  `mcpgdb/resident_mi_value_v1` (depends on char-indexed `GdbMiParser.find_char`), `semihost/reader` `load_smt_json_file`,
  hash functions whose output would change stored digests (`_fnv1a_hex`, `fnv1a32_hex`), and the earlier skips
  (`wrap_text_hard`, `cbor_text_to_bytes`, `platform/wire` `write_text`).
- **Baselines pruned:** exactly the 58 rows `check-text-len-unit-mix.shs --changed origin/release/1.0.0..HEAD src/lib src/app`
  reported stale from `text_len_bounded_byte_scan_baseline.txt` (**601 -> 543**); it reported 0 new / 0 stale unit-mix rows, so
  `text_len_unit_mix_baseline.txt` is unchanged.
- **Regression spec:** `test/01_unit/lib/text/non_ascii_protocol_auth_scanners_spec.spl` (built-in describe/it). On seed
  `D:/dev/cargo-target-ss6b/release/simple.exe run`: before the fix **0/7** (LDAP bytes len 2, signature bytes len 5,
  `caf\u{e9}` == `caf\u{e8}`, fragment `""`, shell quote `'caf\xC3'`, listen port `-1`, LSP frame `""`); after **7/7 PASS**.
- **Existing specs of touched modules, seed `run` after the fix:** PASS — `tls_facade` 5/5, `browser_session_context` 2/2,
  `parent_commit_authenticated_session` 3/3, `email_enrollment` 2/2, `distributed_grant_verification_v2` 6/6, `simple_web_server/config`
  7/7, `trace32_runtime_config` 6/6, `script_signature` 6/6, `endpoint_policy_v1` 3/3, `tooling_gate` 8/8, `hash256_contract` 29/29,
  `windows_image_decode` 4/4, `html_tokenizer` 55/55, `html_tokenizer_abrupt_comment` 4/4, `fat32_format` 5/5, `js_runtime_eval_coload`
  3/3, `endpoint_network_decode_v1` 4/4, `podman_session_v1` 19/19, `traceability/{git_tree 9/9, push_refs 10/10}`,
  `scv/gateway_{draft_service 5/5, service 10/10}`, `plugin/manifest` 5/5, `windows_command_owner_v2` 11/11, batch-7
  `non_ascii_parser_codec_scanners` 3/3. Identical failures with the pre-fix sources restored (pre-existing): `gateway_publish_client_v2`
  7/8, `console_admission_v1` 2/3 (`variable int not found` at spec:16), `browser_session_wasm_host` 106/110. Do not load on the
  seed (pre-existing, outside the edited lines): `udp_utils_{numeric_guard,facade}` (E1003 `parse_address_port`, udp_utils.spl:568),
  `linux/{engine_exec_codec_v3,containment_profile_v1}` (E1003 `distributed_operation_checkpoint_decode_v2`).
  `browser_session_security_boundary_spec` timed out at 900 s.
- Remains open with 543 baselined len()-bounded rows (unit-mix baseline unchanged).

## Cleanup path containment under UTF-8 workspace names

The cleanup predicate used the normalized root's character count as a byte
offset. With a Korean workspace name and the workspace itself in the list
of allowed roots, both source and documentation files passed the predicate.
Switching the root offset to byte length fixed both failures. Seven direct
Cranelift checks of the pure path helpers passed, including the Cargo cache
exception, a build path, an ASCII control and two drive-prefix cases. No files were deleted during
the probe. Other scanner rows remain open.

## UTF-8 source and snapshot paths

Byte-based cuts now use the full source or snapshot prefix in bootstrap
inventory capture, compiler admission, source discovery, native closure
requests and selectors, skip reports and native object cache keys. Direct
Cranelift probes of production helpers and extracted path expressions
reproduced ten incorrect results before the fix. All twelve cases passed
afterward, including short filenames and v1/v2 source key equivalence.
The scanner guard passed for the seven edited source files after removing
eleven baseline entries. Unrelated scanners remain open.

## Platform wire text fields

The three platform writers now prefix the UTF-8 byte length after newline
conversion. Readers decode the entire field before converting newlines back.
Malformed input retains the existing per-byte replacement fallback.

Direct Cranelift probes reproduced the short frame and exercised all three
implementations with reduced platform types and a runtime UTF-8 adapter.
Checks included Korean, accented and supplementary characters, empty and
adjacent fields, cross-endian CRLF conversion and an out-of-range octet.
Other scanner scopes remain open.

## Bridge session keys and task IDs

The bridge sanitizer collapsed both `/日本//café-a` and `/日本//café-b`
to `-日本`. The task collector also cut through a multibyte character when
removing the suffix from `café.task`. The bridge now collapses separators
by character, and the collector uses byte lengths for substring offsets.

Seven direct JIT cases covered both failures, supplementary characters,
and ASCII controls. Two focused interpreter examples verified distinct
session retrieval and explicit task ID precedence. Other scanner rows remain open.

## 2026-12-13 bootstrap CLI values

The bootstrap CLI used a character count as the end offset of 17 byte
slices. It cut the extension off a fixture path and an authority script,
and both `/tmp/café/exec-a` and `/tmp/café/exec-b` became `/tmp/café/exec-`.
The parser now uses byte lengths and checks numeric flags as ASCII bytes.

The Linux interpreter library harness reproduced all three failures in
`test/02_integration/runtime/bootstrap_cli_utf8_spec.spl`. All four examples
passed after the fix, including a full-width digit rejection with an exact
diagnostic. The examples exercise planning only, without spawning a child.

## 2026-12-14 — Compiler claims, editor paths and MCP edit requests

The effect registry dropped the terminal function name after a multibyte
module path, including an ASCII name. The layer equality decoder returned
an empty view or a truncated final character. Both now use the byte end
of the key when there is no second separator. Budget scanning uses bytes
for the ASCII decimal grammar.

Editor paths now use split and byte-offset search for lists, directories,
filenames, extension dots and payload matches. Four new Unicode cases failed
before the fix. The existing Markdown caller test now follows the delegation
to the line renderer.

The nogc_async_mut diag_edit_tools decoder previously stopped at the first escaped quote in the
outer string or truncated the inner values. It now decodes the string once
and parses the complete array with the bounded strict JSON parser. Invalid
batches and batches over 100 edits are rejected before diagnostics or writes.
The tests cover order-independent fields, consecutive edits, escaped quotes,
empty replacements, wrong types and malformed tails. The outer request uses
typed fields from params.arguments or the adapter argument object so an ID
or metadata field cannot select the file. Lazy handlers are separate.

Five baseline rows were removed. Compiler-library interpreter runs covered
the repaired paths. TODO 1267 retains remaining scanner review and native
and stdio qualification.

## 2026-12-14 — Both lazy MCP multi-edit handlers

Both lazy handlers now use the bounded decoder in
`src/app/mcp/nogc_async_mut/multi_edit_core.spl`. The decoder imports
the JSON parser without importing diagnostics or the dispatcher. The lazy
handlers retain request order, including edits that depend on an earlier
replacement. The diagnostic handler retains its reverse order.

Each lazy handler failed two temporary-file examples before the fix. One
handler applied the first edit of a malformed batch. Both now reject the
batch before reading or writing the target. All four examples passed, along
with the 100/101-pair boundary, three lazy import checks and four existing
UTF-8 diagnostic and query cases. These compiler-library interpreter runs
used an unavailable SIMPLE_BINARY to isolate editing from post-edit checks.
Native diagnostics and stdio verification remain under TODO 1267.

## 2026-12-14 — Native interface dependency slices

The last dot of `東京.資料.Icon` is at byte 13 but character 5. The
extractor used the byte position in a character slice, lost the binding
and treated the import as affecting every consumer. On the parent branch,
changing only the package changed the interface digest of a function
returning `i64` even though it never referenced `Icon`.

The scanner now visits bytes for ASCII delimiters and identifier runs and
uses byte offsets for substring extraction. The separate non-ASCII fallback
and seven mixed-unit baseline rows were removed. The identifier alphabet
is unchanged.

The compiler-library interpreter confirmed that re-pointing the import now
changes a dependent digest and preserves the unrelated digest. It also
passed the grouped import, alias, visibility, multiline string, trailing
attribute and five existing interface-index cases. Native build qualification
remains under TODO 1267.

## C6 classified baseline rows (2026-12-17)

The 39 rows left in `scripts/check/text_len_bounded_byte_scan_baseline.txt` are intentional (format: file, function, receiver : reason).

```
src/lib/common/structural/receipt/receipt_codec.spl receipt_put_text s : wire put after receipt_text_ascii check; len() is the byte count for ASCII (given)
src/lib/common/structural/receipt/simpleos_evidence_receipt_v1_codec.spl _text_put s : wire put after _text_valid ASCII check (given)
src/lib/common/crypto/x25519_mlkem768/raw_workload_binding.spl _raw_append_text value : ASCII-guarded wire append (given)
src/lib/nogc_sync_mut/io/path_identity.spl _path_identity_wide path : UTF-16 units from code points on purpose (given)
src/lib/nogc_sync_mut/io/path_identity.spl path_entry_present spelling : char-slice path leaf logic, consistent code-point units (given)
src/lib/common/structural/execution/profile_codec.spl profile_put_text s : wire put guarded by profile_text_ascii; len() equals byte count
src/lib/common/structural/execution/simple_artifact_manifest_v1_codec.spl _sam_put_text value : wire put guarded by _sam_text_valid ASCII check
src/lib/common/plugin/load_plan_receipt.spl _fnv1a_hex s : hash over code points, len()+char_code_at both code-point; byte switch would change derived ids
src/lib/common/spec/evidence/counterpart/manual_projection.spl fnv1a32_hex value : hash over code points, consistent units; byte switch changes derived hash
src/app/sfm_samples/vcs/vcs_layer.spl _vcs_hash payload : hash over code points, consistent units
src/lib/gc_async_mut/gpu/engine2d/host_gpu_draw_ir_event_flow.spl _draw_ir_payload_hash payload_text : hash over code points, consistent units
src/lib/nogc_async_mut/gpu/engine2d/host_gpu_draw_ir_event_flow.spl _draw_ir_payload_hash payload_text : hash over code points, consistent units
src/lib/nogc_async_mut/gpu/engine2d/draw_ir_runtime_queue.spl _engine2d_draw_ir_text_fold value : hash over code points, consistent units
src/lib/editor/services/file_watcher.spl _fw_hash content : change-detection hash over code points, consistent units
src/app/editor/editor_ctrl_core.spl ctrl_dispatch_insert_key key : key.len()==1 + char_code_at(0): one typed code point; char semantics intended
src/app/editor/editor_ctrl_core.spl ctrl_dispatch_palette_key key : key.len()==1 + char_code_at(0): one typed code point
src/app/editor/editor_keymap_dispatch.spl ctrl_handle_command_key key : key.len()==1 + char_code_at(0): one typed code point
src/app/editor/editor_keymap_dispatch.spl ctrl_handle_insert_key key : key.len()==1 + char_code_at(0): one typed code point
src/app/llm_caret/claude_full/ink/events/keyboard_event.spl keyFromParsed seq : seq.len()==1 + char_code_at(0): one code point
src/app/llm_caret/claude_full/ink/log_update.spl needsWidthCompensation char : code-point width logic (char_code_at(0) of one char)
src/lib/gc_async_mut/gpu/engine2d/backend_baremetal.spl _bm_render_text text_val : glyph loop over code points, len()+char_code_at consistent
src/lib/gc_async_mut/gpu/engine2d/helpers_text.spl text_aa_blit_buffer text_val : glyph loop over code points, consistent units
src/lib/gc_async_mut/gpu/engine2d/helpers_text.spl text_render_metrics_to_buf text_val : glyph loop over code points, consistent units
src/lib/gc_async_mut/gpu/engine2d/helpers_text.spl text_render_metrics_to_buf_scale1 text_val : glyph loop over code points, consistent units
src/lib/gc_async_mut/gpu/engine2d/backend_vulkan_font.spl vulkan_bitmap_text_atlas_eligible text_val : atlas eligibility per code point, consistent units
src/lib/gc_async_mut/gpu/engine2d/backend_vulkan_font.spl vulkan_bitmap_text_quads text_val : glyph quads per code point, consistent units
src/lib/nogc_sync_mut/io/windows_clipboard_owner.spl windows_clipboard_write_v1 value : UTF-16 units from code points (len()+char_code_at consistent)
src/app/debug/common/formats/test/golden_elf_dwarf_spec.spl push_string s : test helper in golden spec; consistent code-point loop
src/lib/nogc_async_mut/container/providers/windows/docker_inventory_v2.spl inventory_native_machine_v2 value : UTF-16 units from code points, consistent units
src/lib/editor/view/md_editing.spl _md_parse_i64 raw : digit parse using raw[i:i+1] and char_code_at; consistent code-point units
src/app/llm_caret/redact.spl _redact_ascii_run text_in : runs are split on non-ASCII before this fn (see redact.spl comment); ASCII-only by construction
src/app/llm_caret/redact.spl _match_env_assignment s : called only on pure-ASCII runs from _redact_ascii_run
src/app/editor/editor_controller.spl _dispatch_insert_key key : key.len()==1 + char_code_at(0): one typed code point (EditorController method)
src/app/llm_caret/claude_full/ink/screen.spl intern char : char.len()==1 + char_code_at(0): one code point interned (ink screen)
src/lib/gc_async_mut/gpu/engine2d/backend_metal.spl _dispatch_metal_glyph_atlas_blit text_val : glyph loop over code points, len()+char_code_at consistent
src/lib/gc_async_mut/gpu/engine2d/backend_metal.spl draw_text_hires text_val : glyph loop over code points, len()+char_code_at consistent
src/app/remote_test/binary_placement.spl _remote_normalize_path path : [1:2]/[0:2] slices of an ASCII-verified drive prefix; units consistent
src/app/remote_test/binary_placement.spl _remote_path_has_file_leaf normalized : normalized[1:3]==":/" ASCII-verified prefix; units consistent
src/app/wm_compare/electron_geometry_compare.spl _geometry_json_i32_after rest : char_at loop stops at first non-digit; digit prefix is ASCII so char index == byte index
```

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- `sh scripts/check/check-text-len-unit-mix.shs --selftest`: selftest fixtures OK (`existing ratchets, 20 unsafe typed-binding fixtures, 17 struct-field receiver fixtures and 4 named-field pattern fixtures OK`; trailing whole-tree 191k-fn shell scan canceled after >12m).
- **Reason kept `verification_pending`:** Blocker `blk_c6_deployed_native_stdio_todo_1267` (deployed native CLI/MCP/LSP stdio non-ASCII verification under TODO 1267) remains open.
