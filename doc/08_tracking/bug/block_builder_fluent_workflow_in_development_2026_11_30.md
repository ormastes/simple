# Fluent Tier2 BlockBuilder workflow has no build operation and only placeholder test coverage

- **ID:** `block_builder_fluent_workflow_in_development_2026_11_30`
- **Status:** FIXED (P2)
- **Severity:** P2
- **Filed:** 2026-11-30
- **Updated:** 2026-11-30
- **Location:** `src/compiler/15.blocks/blocks/builder.spl:61`
- **Reproducer:** `test/01_unit/compiler/blocks/builder_api_basic_spec.spl`

## Symptom and Notes

- Current source has free blockbuilder helpers instead of fluent methods and no build operation. builder_api_basic_spec contains Placeholder expecttrue cases; builder_api_spec only asserts a pre-existing unavailable-functions reason while real tests are commented. This is genuinely unfinished workflow, not a negative calibration fixture. Explicit in-development tags must neutralize those placeholder cases even with --all; do not report them as real passing coverage.
- Separate block_doc_templates_and_optional_hook_types_2026_11_30 repair corrects optional hook metadata and working owner examples only. It does not resurrect fluent construction, remove umbrella imports, or qualify Tier2. Future completion requires actual construction/build/parser/validator/IDE hook regressions before removing tags. Telemetry unavailable; no usage estimates or release qualification asserted.
- Initial header-only annotation on pre-existing successful placeholders still yielded27fakepasses under explicit-file invocation, correctly rejected. Replaced placeholder successes with explicit fail guards naming this open unfinished-workflow bug. Canonical exact-source hardlink directory --all sweep:0passed/27in-development,2files, no broad runner skip. Explicit-path semantics remain honest failures. Future completion must replace guards with real fluent operation assertions before removing tags; this open debt is not fixed by metadata repair.

## Difficulty

- Level 3: Complete fluent operation surface and real assertions rather than placeholder tests, preserving optional-hook contracts

## 2026-12-07: Implemented and verified (goal-a2-a2-5)

Implemented fluent `impl BlockBuilder:` methods (`static fn new`, `lexer_mode`, `raw_text`,
`math_mode`, `normal_mode`, `enable_feature`, `disable_feature`, `enable_all_math`,
`enable_pipelines`, `enable_deep_learning`, `simple_parser`, `parser`, `simple_validator`,
`validator`, `const_eval`, `highlighter`, `completer`, `hover_provider`, `doc`, `example`,
`build`, `try_build`) and `blockbuilder_build` in `src/compiler/15.blocks/blocks/builder.spl`,
fixed `blockbuilder_example` `has_output` and `blockbuilder_simple_parser` / `BuiltBlockDef.parse_payload`,
updated `src/compiler/15.blocks/blocks/mod.spl` docs, and replaced placeholder guards in
`builder_api_basic_spec.spl` and `builder_api_spec.spl` with real assertions (removed `@tag:in-development`).

Verified on ARM64 Linux:
- Stage-3 `/home/yoon/dev/simple/bin/simple compile src/compiler/15.blocks/blocks/builder.spl --format=smf`: exit 0
- Seed T0/SSpec `--mode=interpreter` `test/01_unit/compiler/blocks/builder_api_basic_spec.spl`: 26 total, 26 passed, 0 failed
- Seed T0/SSpec `--mode=interpreter` `test/01_unit/compiler/blocks/builder_api_spec.spl`: 33 total, 33 passed, 0 failed
