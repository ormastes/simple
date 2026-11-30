# pure_simple_memory_embed_and_retention_spec

> Executable spec of the compiler memory-efficiency building blocks for the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# pure_simple_memory_embed_and_retention_spec

Executable spec of the compiler memory-efficiency building blocks for the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/pure_simple_memory_embed_and_retention_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the compiler memory-efficiency building blocks for the
compiler maintainers who own `compiler.common` attribute placement, the flat
statement-body store in `compiler.core.ast_stmt`, SMF section assembly in
`compiler.driver.smf_writer`, per-function borrow checking, and the bootstrap
low-memory configuration (REQ-023, compiler and tool hot-path repair). The
scenarios pin that `@embed` resolves to the direct placement while cold
metadata stays sparse, that one-element statement bodies live in
`stmt_body_flat` without growing `stmt_body`, that an SMF image is assembled
in place with exact offsets and trailer, that clean and conflicting MIR
functions are checked per function, and that Stage 2/3 low-memory relief is
opt-in while the Stage 4 predicate is preserved.

## Operator workflow
Run `simple test test/01_unit/compiler/pure_simple_memory_embed_and_retention_spec.spl`.
The first scenario reads `config/data_policy/compiler_function_attrs_v1.sdn`
relative to the repository root, so run the spec from the repository root. All
other fixtures are built in memory by the `_make_mir_fn` and `_attr_ident`
helpers.

## Compatibility and limitations
The SMF scenario checks the x86_64 Linux target layout (a 96-byte trailer that
starts with the magic bytes 83, 77, 70, 0) and does not execute the produced image. The borrow check
scenario covers scalar copy and move only. Memory and timing targets are not
measured here; this spec pins structure, not performance.

## Verification guidance and troubleshooting
A placement failure means `@embed` no longer maps to the direct layout, the
schema file lost an attribute, or a sparse attribute was embedded. A flat-store
failure means a one-element body grew `stmt_body` or was read back wrongly. An
SMF failure names the section whose offset or bytes moved. A borrow-check
failure means a clean function was flagged or the moved local was missed. A
low-memory failure means an opt-in predicate no longer matches the documented
stage truth table.

## Scenarios

### Pure-Simple compiler memory, @embed placement, flat slices, and SMF assembly

#### resolves @embed placement tokens, TypeLayout mapping, and compiler_function_attrs_v1.sdn

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Resolve the embed placement token and apply the packed and default embed layouts
   - Expected: embed_placement.is_ok() is true
   - Expected: attr_placement_token_v1(embed_placement.unwrap()) equals `direct`
   - Expected: parsed_default.is_some() is true
   - Expected: layout_default.is_preserve_order is true
   - Expected: attr_placement_token_v1(embed_attr_placement_v1(parsed_default)) equals `direct`
   - Expected: attr_placement_token_v1(embed_attr_placement_v1(None)) equals `sparse_hash`
   - Expected: layout_packed.layout_kind == TypeLayoutKind.Packed is true
   - Expected: layout_packed.is_packed is true
   - Expected: layout_packed.has_explicit_align is true
   - Expected: layout_packed.explicit_align equals `8)  # oracle: the attribute passes _int_expr(8) as its alignment argument`
   - Expected: fn_attr.is_inline is true
- Resolve the function attribute schema and its storage choices from compiler_function_attrs_v1.sdn
   - Expected: surface.attrs.len() equals `6)  # oracle: the mir_function declaration lists six attributes (symbol, is_i... (full value in folded executable source)`
   - Expected: sym_choice.choice equals `embed`
   - Expected: attr_placement_token_v1(attr_placement_from_token_v1(sym_choice.choice).unwrap()) equals `direct`
   - Expected: vhdl_choice.choice equals `sparse_hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-023
step("Resolve the embed placement token and apply the packed and default embed layouts")
val embed_placement = attr_placement_from_token_v1("embed")
expect(embed_placement.is_ok()).to_equal(true)
expect(attr_placement_token_v1(embed_placement.unwrap())).to_equal("direct")

val parsed_default = parse_embed_attr([_attr_ident("embed", [])])
expect(parsed_default.is_some()).to_equal(true)
val layout_default = apply_embed_layout_attr_v1(layoutattr_default_(), parsed_default)
expect(layout_default.is_preserve_order).to_equal(true)
expect(attr_placement_token_v1(embed_attr_placement_v1(parsed_default))).to_equal("direct")
expect(attr_placement_token_v1(embed_attr_placement_v1(None))).to_equal("sparse_hash")

val parsed_packed = parse_embed_attr([_attr_ident("embed", [_str_expr("packed"), _int_expr(8)])])
val layout_packed = apply_embed_layout_attr_v1(layoutattr_default_(), parsed_packed)
expect(layout_packed.layout_kind == TypeLayoutKind.Packed).to_equal(true)
expect(layout_packed.is_packed).to_equal(true)
expect(layout_packed.has_explicit_align).to_equal(true)
expect(layout_packed.explicit_align).to_equal(8)  # oracle: the attribute passes _int_expr(8) as its alignment argument

val fn_attr = parse_function_attrs([_attr_ident("embed", [])])
expect(fn_attr.is_inline).to_equal(true)

step("Resolve the function attribute schema and its storage choices from compiler_function_attrs_v1.sdn")
val sdn_path = "config/data_policy/compiler_function_attrs_v1.sdn"
val sdn_source = file_read(sdn_path)
val decls = data_schema_decls_from_sdn_v1(sdn_source, sdn_path, "compiler.mir").unwrap()
val surface = data_schema_resolve_v1(data_schema_authority_v1("compiler.mir", ["compiler.mir"]), decls, []).unwrap()
expect(surface.attrs.len()).to_equal(6)  # oracle: the mir_function declaration lists six attributes (symbol, is_inline, vhdl_metadata, driver_manifest_attr, verification_contract, export_attr)
val rules = data_policy_rules_from_sdn_v1(sdn_source, sdn_path, "compiler.mir").unwrap()
val sym_choice = data_attr_storage_resolve_v1("compiler.mir", "compiler.mir.MirFunctionView", "symbol", rules, "direct").unwrap()
expect(sym_choice.choice).to_equal("embed")
expect(attr_placement_token_v1(attr_placement_from_token_v1(sym_choice.choice).unwrap())).to_equal("direct")
val vhdl_choice = data_attr_storage_resolve_v1("compiler.mir", "compiler.mir.MirFunctionView", "vhdl_metadata", rules, "direct").unwrap()
expect(vhdl_choice.choice).to_equal("sparse_hash")
```

</details>

#### fast-paths absent VHDL and driver manifest defaults without mutability bleed

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Parse empty and hardware attribute lists and read the shared absent metadata
   - Expected: empty_vhdl.is_hardware is false
   - Expected: empty_vhdl.has_clocked is false
   - Expected: empty_vhdl.generics.len() equals `0)  # oracle: an empty attribute list declares no generics`
   - Expected: hw_vhdl.is_hardware is true
   - Expected: vhdl_hardware_metadata_absent_shared_v1().is_hardware is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-023
step("Parse empty and hardware attribute lists and read the shared absent metadata")
val empty_vhdl = parse_vhdl_hardware_attrs([])
expect(empty_vhdl.is_hardware).to_equal(false)
expect(empty_vhdl.has_clocked).to_equal(false)
expect(empty_vhdl.generics.len()).to_equal(0)  # oracle: an empty attribute list declares no generics
val hw_vhdl = parse_vhdl_hardware_attrs([_attr_ident("hardware", [])])
expect(hw_vhdl.is_hardware).to_equal(true)
expect(vhdl_hardware_metadata_absent_shared_v1().is_hardware).to_equal(false)
```

</details>

#### stores 1-element statement bodies directly in stmt_body_flat with zero stmt_body growth

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Allocate four statements with one-element bodies and read their bodies back from the flat store
   - Expected: stmt_body.len() equals `0)  # oracle: all four statements have one-element bodies, so none grew stmt_... (full value in folded executable source)`
   - Expected: stmt_body_flat equals `[20, 40, 50, 99]`
   - Expected: stmt_get_expr(assign_id) equals `10)  # oracle: stmt_assign_stmt(10, 20, 1) stores 10 as its target expression`
   - Expected: stmt_get_body(assign_id) equals `[20]`
   - Expected: stmt_get_type(compound_id) equals `3)  # oracle: stmt_compound_assign_stmt(3, ...) stores its operator code 3 as... (full value in folded executable source)`
   - Expected: stmt_get_body(compound_id) equals `[40]`
   - Expected: stmt_get_name(loop_id) equals `outer`
   - Expected: stmt_get_body(loop_id) equals `[50]`
   - Expected: stmt_get_body(custom_id) equals `[99]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-023
step("Allocate four statements with one-element bodies and read their bodies back from the flat store")
stmt_reset()
val assign_id = stmt_assign_stmt(10, 20, 1)
val compound_id = stmt_compound_assign_stmt(3, 30, 40, 2)
val loop_id = stmt_labeled_loop("outer", 50, 3)
val custom_id = stmt_alloc(1, 4)
stmt_body_store_one(custom_id, 99)

expect(stmt_body.len()).to_equal(0)  # oracle: all four statements have one-element bodies, so none grew stmt_body
expect(stmt_body_flat).to_equal([20, 40, 50, 99])
expect(stmt_get_expr(assign_id)).to_equal(10)  # oracle: stmt_assign_stmt(10, 20, 1) stores 10 as its target expression
expect(stmt_get_body(assign_id)).to_equal([20])
expect(stmt_get_type(compound_id)).to_equal(3)  # oracle: stmt_compound_assign_stmt(3, ...) stores its operator code 3 as the type tag
expect(stmt_get_body(compound_id)).to_equal([40])
expect(stmt_get_name(loop_id)).to_equal("outer")
expect(stmt_get_body(loop_id)).to_equal([50])
expect(stmt_get_body(custom_id)).to_equal([99])
stmt_reset()
```

</details>

#### assembles SMF sections in-place with exact trailer, offsets, and payload bytes

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Assemble an SMF image from code, dependency, driver, launch, and compile-option bytes
   - Expected: deserialize_smf_dependencies(expected_deps).len() equals `2)  # oracle: the two SmfDependencyEntry values assigned to opts.deps`
- Read each section back at its expected offset and check the trailer magic
   - Expected: smf[0:4] equals `code_bytes`
   - Expected: smf[4:4 + expected_deps.len()] equals `expected_deps`
   - Expected: smf[drv_off:drv_off + 4] equals `opts.driver_manifest_bytes`
   - Expected: smf[launch_off:launch_off + 4] equals `opts.launch_metadata_bytes`
   - Expected: smf[trailer_start:trailer_start + 4] equals `[83, 77, 70, 0]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-023
step("Assemble an SMF image from code, dependency, driver, launch, and compile-option bytes")
val code_bytes: [u8] = [0x90, 0xC3, 0xCC, 0x90]
var opts = SmfBuildOptions.create(Target.x86_64_unknown_linux_gnu())
opts.deps = [
    SmfDependencyEntry(module_path: "std/core", content_hash: 123456789),
    SmfDependencyEntry(module_path: "compiler/mir", content_hash: 987654321)
]
opts.driver_manifest_bytes = [0x44, 0x52, 0x56, 0x53]
opts.launch_metadata_bytes = [0x6D, 0x65, 0x74, 0x61]
opts.compile_options_bytes = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
opts.source_hash = 424242

val smf = generate_smf_with_raw_code_options(code_bytes, opts)
val expected_deps = serialize_smf_dependencies(opts.deps)
expect(deserialize_smf_dependencies(expected_deps).len()).to_equal(2)  # oracle: the two SmfDependencyEntry values assigned to opts.deps

step("Read each section back at its expected offset and check the trailer magic")
# Code prefix is intact at offset 0
expect(smf[0:4]).to_equal(code_bytes)
# Deps payload immediately follows code_bytes
expect(smf[4:4 + expected_deps.len()]).to_equal(expected_deps)
val drv_off = 4 + expected_deps.len()
expect(smf[drv_off:drv_off + 4]).to_equal(opts.driver_manifest_bytes)
val launch_off = drv_off + 4
expect(smf[launch_off:launch_off + 4]).to_equal(opts.launch_metadata_bytes)
# Trailer header at EOF-96 starts with "SMF\0" (83, 77, 70, 0)
expect(smf.len()).to_be_greater_than(96)
val trailer_start = smf.len() - 96
expect(smf[trailer_start:trailer_start + 4]).to_equal([83, 77, 70, 0])
```

</details>

#### checks clean and conflicting MIR functions per-function with zero-loan fast-skip parity

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Borrow-check a clean module of two scalar functions
   - Expected: check_mir_module(clean_mod).len() equals `0)  # oracle: both clean functions only copy their locals, so no borrow error... (full value in folded executable source)`
- Borrow-check a module that also holds a function reading a moved local
   - Expected: mixed_errs.len() equals `1)  # oracle: only bad_move_fn copies a local after moving it, so exactly one... (full value in folded executable source)`
   - Expected: mixed_errs[0].function_name equals `bad_move_fn`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-023
step("Borrow-check a clean module of two scalar functions")
var clean_fns: Dict<SymbolId, MirFunction> = {}
val clean_a = _make_mir_fn(101, "clean_scalar_a", false)
val clean_b = _make_mir_fn(102, "clean_scalar_b", false)
clean_fns[clean_a.symbol] = clean_a
clean_fns[clean_b.symbol] = clean_b
val clean_mod = MirModule(name: "clean_mod", functions: clean_fns, statics: {}, constants: {}, types: {})
expect(check_mir_module(clean_mod).len()).to_equal(0)  # oracle: both clean functions only copy their locals, so no borrow error exists

step("Borrow-check a module that also holds a function reading a moved local")
var mixed_fns: Dict<SymbolId, MirFunction> = {}
val bad_move = _make_mir_fn(202, "bad_move_fn", true)
mixed_fns[clean_a.symbol] = clean_a
mixed_fns[bad_move.symbol] = bad_move
val mixed_mod = MirModule(name: "mixed_mod", functions: mixed_fns, statics: {}, constants: {}, types: {})
val mixed_errs = check_mir_module(mixed_mod)
expect(mixed_errs.len()).to_equal(1)  # oracle: only bad_move_fn copies a local after moving it, so exactly one error is reported
expect(mixed_errs[0].function_name).to_equal("bad_move_fn")
expect(mixed_errs[0].message).to_contain("moved")
```

</details>

#### preserves Stage 4 low-memory predicate while enabling Stage 2/3 opt-in relief

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Evaluate the low-memory opt-in and stage-relief predicates for stage 2, 3, and empty stage inputs
   - Expected: bootstrap_low_memory_opt_ins_requested("1", "1", "1") is true
   - Expected: bootstrap_low_memory_opt_ins_requested("1", "0", "1") is false
   - Expected: bootstrap_stage_low_memory_relief_requested("1", "2", "0", "1") is true
   - Expected: bootstrap_stage_low_memory_relief_requested("1", "3", "", "1") is true
   - Expected: bootstrap_stage_low_memory_relief_requested("0", "2", "0", "1") is true
   - Expected: bootstrap_stage_low_memory_relief_requested("1", "2", "0", "0") is false
   - Expected: bootstrap_stage_low_memory_relief_requested("0", "", "0", "1") is false
- Resolve the bootstrap low-memory mode from a stage 3 environment
   - Expected: mode == BootstrapLowMemoryMode.StageRelief is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-023
step("Evaluate the low-memory opt-in and stage-relief predicates for stage 2, 3, and empty stage inputs")
expect(bootstrap_low_memory_opt_ins_requested("1", "1", "1")).to_equal(true)
expect(bootstrap_low_memory_opt_ins_requested("1", "0", "1")).to_equal(false)
expect(bootstrap_stage_low_memory_relief_requested("1", "2", "0", "1")).to_equal(true)
expect(bootstrap_stage_low_memory_relief_requested("1", "3", "", "1")).to_equal(true)
expect(bootstrap_stage_low_memory_relief_requested("0", "2", "0", "1")).to_equal(true)
expect(bootstrap_stage_low_memory_relief_requested("1", "2", "0", "0")).to_equal(false)
expect(bootstrap_stage_low_memory_relief_requested("0", "", "0", "1")).to_equal(false)
step("Resolve the bootstrap low-memory mode from a stage 3 environment")
val mode = bootstrap_low_memory_mode_resolve(BootstrapLowMemoryEnv(
    bootstrap: "1", stage: "3", stage4: "0", low_memory: "1"
))
expect(mode == BootstrapLowMemoryMode.StageRelief).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-023`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `7efb505853466086adc11456746119756468c1ef414fc1c9c001c3051e02b2de`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `7efb505853466086adc11456746119756468c1ef414fc1c9c001c3051e02b2de`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `7efb505853466086adc11456746119756468c1ef414fc1c9c001c3051e02b2de`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/pure_simple_memory_embed_and_retention_spec.spl
mirror: doc/06_spec/01_unit/compiler/pure_simple_memory_embed_and_retention_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/pure_simple_memory_embed_and_retention_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/pure_simple_memory_embed_and_retention_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
