# Block source examples confuse literal templates and unfinished builder API; built hook types contradict Option matches

- **ID:** `block_doc_templates_and_optional_hook_types_2026_11_30`
- **Status:** FIXED (P2)
- **Severity:** P2
- **Filed:** 2026-11-30
- **Updated:** 2026-11-30
- **Location:** `src/compiler/15.blocks/blocks/builder.spl:451`
- **Reproducer:** `test/01_unit/compiler/blocks/block_owner_examples_spec.spl`

## Symptom and Notes

- Frozen baseline campaign: text_transforms line26 variable name notfound, validators line60 BlockBuilder notfound, mod all4examples fail BuiltBlockDef.validate Some expectsOption foundfunction. Current BuiltBlockDef declares5optional hook fields as plainfn despite Some/None match in all5consumer methods. Correct Option declarations rather than removing umbrella dependency or exporting private functions merely for examples.
- SQL actual contract probe exit0 once: exported SqlQuery and SqlKind constructor plus BlockValue.Sql works; validate_sql postgres yields0 errors and unknown dialect yields1 meaningful error. Replace nonexistent parse_sql_helper/BlockBuilder illustration with direct real validator contract. Template data must use literal raw string to avoid premature interpolation.
- Fluent Tier2 construction remains genuinely unfinished: no build function, methods desugared to freefunctions; builder_api_basic_spec contains Placeholder expecttrue, builder_api_spec only checks a reason and comments realtests. Do not claim fluent workflow readiness after optional hook metadata repair; track and label unfinished API separately. No token telemetry or native qualification claims.
- After coherent optional-hook repair: canonical real regression declared2 executed2 passed2 failed0; corrected template sourcecase and SQL sourcecase pass. Umbrella firstcase then exposed private validated_block import. One same-owner canonical callback probe proves implemented validated_block plus all3 explicitly documented compatibility aliases, including parser/validator/const outputs, exit0; only those4 declarations made public. Tier2 remains unfinished. Initial probe harness used unsupported raw triple-single literal and failed before graph load; corrected fixture-file harness, not product language change.
- Terminal compiler evidence: real optional-hook unit2/2PASS; corrected template1 and SQL1 canonical sourcecasesPASS, unchanged green indent excluded; umbrella remaining4sourcecasesPASS after4proven public Tier1 declarations, total6 sourceexamples repaired. No Tier2 build API resurrected. Exact-source hardlink canonicaldirectory --all sweep after failguards:0passed,27visible in-development expectedfailures across2files, repeated after shared-policy implementation change only. Generated/manual spec1complete0stubs; final deny-blocker scan exit0. Phase1diagnostic only, MC/DC absent, no native or whole-suite qualification.

## Difficulty

- Level 2: Three bounded example causes plus direct optional-hook type owner, preserve working Tier1/Tier3 and distinguish unfinished fluent workflow

## 2026-12-07: Verified and closed (goal-a2-a2-5)

Verified landed `BuiltBlockDef` `Option` hook contracts, Tier1 public exports, and block owner
examples (`0e6b4ad45f7`) on ARM64 Linux:
- Stage-3 `/home/yoon/dev/simple/bin/simple compile src/compiler/15.blocks/blocks/builder.spl --format=smf`: exit 0
- Seed T0/SSpec `--mode=interpreter` `test/01_unit/compiler/blocks/block_owner_examples_spec.spl`: 2 total, 2 passed, 0 failed
- Seed T0/SSpec `--mode=interpreter` `test/01_unit/compiler/blocks/typed_parser_highlighting_spec.spl`: 12 total, 12 passed, 0 failed
