# carbon_compiler_lib_cutover_spec

> System-level verification for Wave 4D (M2 Carbon compiler library cutover and M5 Phase 1 canonical launchers plus the 3-script bootstrap allowlist audit). Readers: compiler, build-system, and bootstrap maintainers validating that Carbon's 16-pack manifest, incremental library-unit link keys, thin Phase 1 launcher, and 3-script allowlist tracker behave fail-closed on `release/1.0.0`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# carbon_compiler_lib_cutover_spec

System-level verification for Wave 4D (M2 Carbon compiler library cutover and M5 Phase 1 canonical launchers plus the 3-script bootstrap allowlist audit). Readers: compiler, build-system, and bootstrap maintainers validating that Carbon's 16-pack manifest, incremental library-unit link keys, thin Phase 1 launcher, and 3-script allowlist tracker behave fail-closed on `release/1.0.0`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/03_system/compiler/carbon_compiler_lib_cutover_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
System-level verification for Wave 4D (M2 Carbon compiler library cutover and M5 Phase 1 canonical launchers plus the 3-script bootstrap allowlist audit). Readers: compiler, build-system, and bootstrap maintainers validating that Carbon's 16-pack manifest, incremental library-unit link keys, thin Phase 1 launcher, and 3-script allowlist tracker behave fail-closed on `release/1.0.0`.
Design: `doc/05_design/infra/bootstrap_redesign_carbon_architecture_v1.md`. Replan: `doc/03_plan/infra/bootstrap/bootstrap_redesign_carbon_review_replan_2026-12-06.md`.
## Operator workflow
SIMPLE_LIB=src bin/local/simple test test/03_system/compiler/carbon_compiler_lib_cutover_spec.spl --mode=interpreter
## Compatibility and limitations
Exercises the live POSIX shell entrypoints (`build-carbon-libs.shs`, `phase1.sh`, `check-bootstrap-three-script-allowlist.shs`) and the pure library-unit planner/linker (`library_unit_plan_v1`, `library_unit_link_set_v1`, `library_unit_link_key_inputs_v1`). Windows `phase1.bat` structure is verified by the allowlist audit's batch syntax check.
## Verification guidance and troubleshooting
If `--check-versions` fails with `VERSION_BUMP_REQUIRED`, bump the edited pack's semver/ABI in `config/build/carbon_lib_packs.sdn`. If `--strict` unexpectedly exits 0 before M5 cutover, inspect `scripts/bootstrap/` for missing legacy migration inventory entries.

## Scenarios

### M2 Carbon compiler library cutover and M5 Phase 1 allowlist audit

#### verifies live build-carbon-libs.shs --check-versions across all 16 packs and 6 compiler packs

- Run live scripts/build/build-carbon-libs.shs --check-versions
- Verify 16 packs pass with 0 cycles and all 6 compiler packs appear in the plan and manifest
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CARBON-M2-001
step("Run live scripts/build/build-carbon-libs.shs --check-versions")
val (out, err, code) = process_run("/bin/sh", ["scripts/build/build-carbon-libs.shs", "--check-versions"])
step("Verify 16 packs pass with 0 cycles and all 6 compiler packs appear in the plan and manifest")
expect(code).to_equal(0)
expect(out).to_contain("PASS — 16 pack(s) verified")
expect(out).to_contain("0 cycles, versions valid")
expect(out).to_contain("version_bump_required: 0")
expect(out).to_contain("compiler_front")
expect(out).to_contain("compiler_hir")
expect(out).to_contain("compiler_mir")
expect(out).to_contain("compiler_codegen")
expect(out).to_contain("compiler_interp")
expect(out).to_contain("compiler_driver")
val manifest_text = match read_file_text_result("config/build/carbon_lib_packs.sdn"):
    case Ok(s): s
    case Err(_): ""
expect(manifest_text).to_contain("compiler_front, compiler, library")
expect(manifest_text).to_contain("compiler_hir, compiler, library")
expect(manifest_text).to_contain("compiler_mir, compiler, library")
expect(manifest_text).to_contain("compiler_codegen, compiler, library")
expect(manifest_text).to_contain("compiler_interp, compiler, library")
expect(manifest_text).to_contain("compiler_driver, compiler, library")
```

</details>

#### passes live build-carbon-libs.shs --selftest covering cold, warm, body-edit relink-only, iface-edit, and cycle rejection

- Run live scripts/build/build-carbon-libs.shs --selftest
- Confirm all 6 isolated pack selftests pass
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CARBON-M2-002
step("Run live scripts/build/build-carbon-libs.shs --selftest")
val (out, err, code) = process_run("/bin/sh", ["scripts/build/build-carbon-libs.shs", "--selftest"])
step("Confirm all 6 isolated pack selftests pass")
expect(code).to_equal(0)
expect(out).to_contain("PASS — all 6 carbon lib pack selftests passed")
expect(out).to_contain("body-relink-only")
expect(out).to_contain("cycle-fail")
```

</details>

#### shares single compiler library publications across CLI, BuildRunner, and TestRunner and separates private-body RELINK_ONLY from exported-interface invalidation

- Plan the 3-consumer cutover graph (CLI, BuildRunner, TestRunner -> compiler_mir -> compiler_hir -> compiler_front)
   - Expected: plan.len() equals `6`
   - Expected: plan[0].name equals `compiler_front`
   - Expected: plan[0].level equals `0`
   - Expected: plan[1].name equals `compiler_hir`
   - Expected: plan[1].level equals `1`
   - Expected: plan[2].name equals `compiler_mir`
   - Expected: plan[2].level equals `2`
- Compute cold link sets for CLI, BuildRunner, and TestRunner and confirm identical shared unit keys
   - Expected: cli_cold.len() equals `3`
   - Expected: build_cold.len() equals `3`
   - Expected: test_cold.len() equals `3`
   - Expected: cli_cold[0].unit equals `compiler_mir`
   - Expected: cli_cold[1].unit equals `compiler_hir`
   - Expected: cli_cold[2].unit equals `compiler_front`
   - Expected: front_cold_key equals `library_unit_cache_key_v1(PRODUCER_ID, "src-front-v1", [])`
   - Expected: _key_for(build_cold, "compiler_front") equals `front_cold_key`
   - Expected: _key_for(test_cold, "compiler_front") equals `front_cold_key`
   - Expected: _key_for(build_cold, "compiler_hir") equals `hir_cold_key`
   - Expected: _key_for(test_cold, "compiler_hir") equals `hir_cold_key`
   - Expected: _key_for(build_cold, "compiler_mir") equals `mir_cold_key`
   - Expected: _key_for(test_cold, "compiler_mir") equals `mir_cold_key`
   - Expected: _join_link_inputs(build_cold) equals `cli_cold_link`
   - Expected: _join_link_inputs(test_cold) equals `cli_cold_link`
- Verify warm repeat yields identical expected unit keys and link inputs
   - Expected: _join_link_inputs(cli_warm) equals `cli_cold_link`
- Verify private-body edit in compiler_front re-keys only compiler_front and consumer link inputs (RELINK_ONLY)
   - Expected: front_body_key == front_cold_key is false
   - Expected: _key_for(cli_body, "compiler_hir") equals `hir_cold_key`
   - Expected: _key_for(cli_body, "compiler_mir") equals `mir_cold_key`
   - Expected: _key_for(build_body, "compiler_front") equals `front_body_key`
   - Expected: _key_for(test_body, "compiler_front") equals `front_body_key`
   - Expected: cli_body_link == cli_cold_link is false
   - Expected: _join_link_inputs(build_body) equals `cli_body_link`
   - Expected: _join_link_inputs(test_body) equals `cli_body_link`
- Verify exported-interface edit in compiler_front ripples to dependent compiler_hir and compiler_mir units
   - Expected: _key_for(cli_api, "compiler_front") == front_body_key is false
   - Expected: _key_for(cli_api, "compiler_hir") == hir_cold_key is false
   - Expected: _key_for(cli_api, "compiler_mir") == mir_cold_key is false
   - Expected: _join_link_inputs(build_api) equals `_join_link_inputs(cli_api)`
   - Expected: _join_link_inputs(test_api) equals `_join_link_inputs(cli_api)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 89 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CARBON-M2-003
step("Plan the 3-consumer cutover graph (CLI, BuildRunner, TestRunner -> compiler_mir -> compiler_hir -> compiler_front)")
val plan = build_three_consumer_plan()
expect(plan.len()).to_equal(6)
expect(plan[0].name).to_equal("compiler_front")
expect(plan[0].level).to_equal(0)
expect(plan[1].name).to_equal("compiler_hir")
expect(plan[1].level).to_equal(1)
expect(plan[2].name).to_equal("compiler_mir")
expect(plan[2].level).to_equal(2)

step("Compute cold link sets for CLI, BuildRunner, and TestRunner and confirm identical shared unit keys")
val cold_src = _cutover_sources("src-front-v1")
val cold_ifc = _cutover_ifaces("iface-front-v1")
val cli_cold = match library_unit_link_set_v1(plan, "CLI", PRODUCER_ID, cold_src, cold_ifc):
    case Ok(xs): xs
    case Err(_): []
val build_cold = match library_unit_link_set_v1(plan, "BuildRunner", PRODUCER_ID, cold_src, cold_ifc):
    case Ok(xs): xs
    case Err(_): []
val test_cold = match library_unit_link_set_v1(plan, "TestRunner", PRODUCER_ID, cold_src, cold_ifc):
    case Ok(xs): xs
    case Err(_): []
expect(cli_cold.len()).to_equal(3)
expect(build_cold.len()).to_equal(3)
expect(test_cold.len()).to_equal(3)
expect(cli_cold[0].unit).to_equal("compiler_mir")
expect(cli_cold[1].unit).to_equal("compiler_hir")
expect(cli_cold[2].unit).to_equal("compiler_front")

val front_cold_key = _key_for(cli_cold, "compiler_front")
val hir_cold_key = _key_for(cli_cold, "compiler_hir")
val mir_cold_key = _key_for(cli_cold, "compiler_mir")
expect(front_cold_key).to_equal(library_unit_cache_key_v1(PRODUCER_ID, "src-front-v1", []))
expect(_key_for(build_cold, "compiler_front")).to_equal(front_cold_key)
expect(_key_for(test_cold, "compiler_front")).to_equal(front_cold_key)
expect(_key_for(build_cold, "compiler_hir")).to_equal(hir_cold_key)
expect(_key_for(test_cold, "compiler_hir")).to_equal(hir_cold_key)
expect(_key_for(build_cold, "compiler_mir")).to_equal(mir_cold_key)
expect(_key_for(test_cold, "compiler_mir")).to_equal(mir_cold_key)
val cli_cold_link = _join_link_inputs(cli_cold)
expect(_join_link_inputs(build_cold)).to_equal(cli_cold_link)
expect(_join_link_inputs(test_cold)).to_equal(cli_cold_link)

step("Verify warm repeat yields identical expected unit keys and link inputs")
val cli_warm = match library_unit_link_set_v1(plan, "CLI", PRODUCER_ID, cold_src, cold_ifc):
    case Ok(xs): xs
    case Err(_): []
expect(_join_link_inputs(cli_warm)).to_equal(cli_cold_link)

step("Verify private-body edit in compiler_front re-keys only compiler_front and consumer link inputs (RELINK_ONLY)")
val body_src = _cutover_sources("src-front-v2-body")
val cli_body = match library_unit_link_set_v1(plan, "CLI", PRODUCER_ID, body_src, cold_ifc):
    case Ok(xs): xs
    case Err(_): []
val build_body = match library_unit_link_set_v1(plan, "BuildRunner", PRODUCER_ID, body_src, cold_ifc):
    case Ok(xs): xs
    case Err(_): []
val test_body = match library_unit_link_set_v1(plan, "TestRunner", PRODUCER_ID, body_src, cold_ifc):
    case Ok(xs): xs
    case Err(_): []
val front_body_key = _key_for(cli_body, "compiler_front")
expect(front_body_key == front_cold_key).to_equal(false)
expect(_key_for(cli_body, "compiler_hir")).to_equal(hir_cold_key)
expect(_key_for(cli_body, "compiler_mir")).to_equal(mir_cold_key)
expect(_key_for(build_body, "compiler_front")).to_equal(front_body_key)
expect(_key_for(test_body, "compiler_front")).to_equal(front_body_key)
val cli_body_link = _join_link_inputs(cli_body)
expect(cli_body_link == cli_cold_link).to_equal(false)
expect(_join_link_inputs(build_body)).to_equal(cli_body_link)
expect(_join_link_inputs(test_body)).to_equal(cli_body_link)

step("Verify exported-interface edit in compiler_front ripples to dependent compiler_hir and compiler_mir units")
val api_src = _cutover_sources("src-front-v3-api")
val api_ifc = _cutover_ifaces("iface-front-v2-api")
val cli_api = match library_unit_link_set_v1(plan, "CLI", PRODUCER_ID, api_src, api_ifc):
    case Ok(xs): xs
    case Err(_): []
val build_api = match library_unit_link_set_v1(plan, "BuildRunner", PRODUCER_ID, api_src, api_ifc):
    case Ok(xs): xs
    case Err(_): []
val test_api = match library_unit_link_set_v1(plan, "TestRunner", PRODUCER_ID, api_src, api_ifc):
    case Ok(xs): xs
    case Err(_): []
expect(_key_for(cli_api, "compiler_front") == front_body_key).to_equal(false)
expect(_key_for(cli_api, "compiler_hir") == hir_cold_key).to_equal(false)
expect(_key_for(cli_api, "compiler_mir") == mir_cold_key).to_equal(false)
expect(_join_link_inputs(build_api)).to_equal(_join_link_inputs(cli_api))
expect(_join_link_inputs(test_api)).to_equal(_join_link_inputs(cli_api))
```

</details>

#### verifies canonical phase1.sh --dry-run and fail-closed unknown flag plus 3-script bootstrap allowlist --report and --strict modes

- Run live scripts/bootstrap/phase1.sh --dry-run and confirm delegated plan markers
   - Expected: p1_code equals `0`
- Verify scripts/bootstrap/phase1.sh fails closed with exit 2 on unknown flags
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: u_code equals `2`
- Run live scripts/check/check-bootstrap-three-script-allowlist.shs --report and confirm PASS SDN summary
   - Expected: rep_code equals `0`
- Run live scripts/check/check-bootstrap-three-script-allowlist.shs --strict and confirm fail-closed exit 1 while legacy scripts remain
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: str_code equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CARBON-M5-001
step("Run live scripts/bootstrap/phase1.sh --dry-run and confirm delegated plan markers")
val (p1_out, p1_err, p1_code) = process_run("/bin/sh", ["scripts/bootstrap/phase1.sh", "--dry-run"])
expect(p1_code).to_equal(0)
expect(p1_out).to_contain("launcher=phase1.sh")
expect(p1_out).to_contain("stage=phase1")
expect(p1_out).to_contain("delegate=scripts/bootstrap/bootstrap.shs")
expect(p1_out).to_contain("PHASE_PLAN|phase=1|")

step("Verify scripts/bootstrap/phase1.sh fails closed with exit 2 on unknown flags")
val (_u_out, u_err, u_code) = process_run("/bin/sh", ["scripts/bootstrap/phase1.sh", "--unknown-flag"])
expect(u_code).to_equal(2)
expect(u_err).to_contain("unknown option")

step("Run live scripts/check/check-bootstrap-three-script-allowlist.shs --report and confirm PASS SDN summary")
val (rep_out, rep_err, rep_code) = process_run("/bin/sh", ["scripts/check/check-bootstrap-three-script-allowlist.shs", "--report"])
expect(rep_code).to_equal(0)
expect(rep_out).to_contain("simple-bootstrap-allowlist-audit/1")
expect(rep_out).to_contain("mode: \"report\"")
expect(rep_out).to_contain("status: \"PASS\"")
expect(rep_out).to_contain("canonical_present: 3")
expect(rep_out).to_contain("canonical_syntax_ok: 3")
expect(rep_out).to_contain("protected_transitional_count:")
expect(rep_out).to_contain("legacy_extra_count:")

step("Run live scripts/check/check-bootstrap-three-script-allowlist.shs --strict and confirm fail-closed exit 1 while legacy scripts remain")
val (str_out, str_err, str_code) = process_run("/bin/sh", ["scripts/check/check-bootstrap-three-script-allowlist.shs", "--strict"])
expect(str_code).to_equal(1)
expect(str_out).to_contain("simple-bootstrap-allowlist-audit/1")
expect(str_out).to_contain("mode: \"strict\"")
expect(str_out).to_contain("status: \"FAIL\"")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
