# Contract spec: test/01_unit/compiler/driver/native_build_jit_ambiguity_source_spec.spl

> Audience: engineers owning the pinned repository sources. Purpose: keep the pinned observable

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 12 | 12 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Contract spec: test/01_unit/compiler/driver/native_build_jit_ambiguity_source_spec.spl

Audience: engineers owning the pinned repository sources. Purpose: keep the pinned observable

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/native_build_jit_ambiguity_source_spec.spl` |
| Updated | 2026-08-27 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience

Audience: engineers owning the pinned repository sources. Purpose: keep the pinned observable
contracts red-visible, so a regression in the owned code fails this spec
instead of shipping silently.

## Scope and Preconditions

Precondition: the repository working tree holds the subject code under test.
Each scenario exercises the subject and asserts its observable contract; no
behavior outside the named subject is claimed.

## Primary Workflow

Run the scenarios; each one drives the subject through its pinned contract
and asserts the expected observable outcome with an executed oracle.

## Unsupported / Limitations

Only the pinned contracts are asserted here; end-to-end and integration
behavior of the surrounding system is covered by companion specs.

## Verification and Recovery

A red scenario names the contract that regressed. Recover by restoring the
pinned behavior in the subject; verify with
`bin/simple test test/01_unit/compiler/driver/native_build_jit_ambiguity_source_spec.spl` and a green Results line.

## Scenarios

### native-build JIT ambiguity source guards

#### keeps codegen cleanup with the compiled module and the JIT provider

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-UNIT
step("Check the typed backend owner and the driver's static JIT route")
val backend_src = file_read("src/compiler/70.backend/backend/compiler.spl")
val codegen_src = file_read("src/compiler/70.backend/codegen.spl")
val driver_src = file_read("src/compiler/80.driver/driver_pipeline_execution.spl")
val lane = file_read("src/compiler/70.backend/backend/static_jit_lane.spl")
val provider = file_read("src/compiler/70.backend/backend/static_backend_cranelift_jit_lane.spl")
val adapter = file_read("src/compiler/70.backend/backend/cranelift_codegen_adapter.spl")
expect(backend_src).to_contain("compiled.release_codegen_module()")
expect(codegen_src).to_contain("fn release_codegen_module():")
expect(codegen_src).to_contain("self.codegen.free_module()")
expect(driver_src).to_contain("k1_jit_lane_run_modules_v1(modules)")
expect(lane).to_contain("_k1_jit_lanes_v1[0].jit_run_fn(modules)")
expect(provider).to_contain("StaticJitLaneV1(\"cranelift\", _cranelift_jit_run,")
expect(provider).to_contain("match cranelift_jit_run_main(entry_module):")
step("Check provider cleanup on failed finalization and after the entry call")
val jit = adapter.split("pub fn cranelift_jit_run_main(")[1].split("pub fn cranelift_compile_module_direct(")[0]
expect(jit).to_contain("if cranelift_finalize_module(cl_module) == 0:\n        cranelift_free_module(cl_module)")
expect(jit).to_contain("val result = cranelift_call_function_ptr(entry, 0, 0)\n    cranelift_free_module(cl_module)\n    Ok(result)")
for src in [backend_src, codegen_src, driver_src, lane, provider, jit]:
    expect(src.contains("rt_jit_cleanup")).to_equal(false)
```

</details>

#### reports unresolved symbols before writing linker output when deferral is disabled

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-UNIT
step("Check the unresolved symbol error before linker output")
val src = file_read("src/compiler/70.backend/linker/link.spl")
val sections = src.split("val write_result = self.write_output()")
expect(sections.len()).to_equal(2)
val before_output = sections[0]
expect(before_output).to_contain("if not self.unresolved.is_empty() and not self.config.allow_deferred:")
expect(before_output).to_contain("kind: LinkErrorKind.SymbolNotFound")
expect(before_output).to_contain("return LinkResult.Error(\n                message: \"Unresolved symbols\"")
expect(src.contains("self.lazy_inst.instantiate_all_missing(")).to_equal(false)
```

</details>

#### clears JIT progress on both update failure and successful instantiation

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-LOCAL-001
step("Check list rebuilding and both JIT cleanup paths")
val src = file_read("src/compiler/99.loader/jit_instantiator.spl")
expect(src).to_contain("in_progress: [text]")
expect(src).to_contain("self.in_progress = self.in_progress.push(name)")
expect(src).to_contain("if self.in_progress[index] != value:\n                kept.push(self.in_progress[index])")
expect(src).to_contain("self.in_progress = kept")
expect(src).to_contain("case Err(update_error):\n                    self._drop_in_progress(name)\n                    self.depth = self.depth - 1\n                    return JitInstantiationResult.UpdateFailed(")
expect(src).to_contain("self._drop_in_progress(name)\n        self.depth = self.depth - 1\n        JitInstantiationResult.Success(")
expect(src.contains("in_progress: Set<text>")).to_equal(false)
expect(src.contains("self.in_progress = self.in_progress.insert(name)")).to_equal(false)
expect(src.contains("self.in_progress = self.in_progress.remove(name)")).to_equal(false)
```

</details>

#### keeps linker symbol collection and unresolved tracking receiver-explicit

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-UNIT
step("keeps linker symbol collection and unresolved tracking receiver-explicit")
val src = file_read("src/compiler/70.backend/linker/link.spl")
expect(src).to_contain("unresolved: [text]")
expect(src).to_contain("val smf_reader: SmfReaderImpl = reader")
expect(src).to_contain("for symbol in smf_reader.exported_symbols():")
expect(src).to_contain("unresolved: []")
expect(src).to_contain("var seen_unresolved: Dict<text, bool> = {}")
expect(src).to_contain("for existing in self.unresolved:\n            seen_unresolved[existing] = true")
expect(src).to_contain("if not self.symbols.has(symbol.name) and not seen_unresolved.has(symbol.name):\n                        seen_unresolved[symbol.name] = true")
expect(src).to_contain("self.unresolved = self.unresolved.push(symbol.name)")
expect(src).to_not_contain("unresolved: Set<text>")
expect(src).to_not_contain("for symbol in reader.exported_symbols():")
expect(src).to_not_contain("\n                        self.unresolved.push(symbol.name)")
```

</details>

#### removes the dead generic backend run_module ambiguity surface

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-UNIT
step("removes the dead generic backend run_module ambiguity surface")
val src = file_read("src/compiler/80.driver/driver.spl")
expect(src).to_not_contain("fn run_module(backend: Backend, module: HirModule)")        expect(src).to_not_contain("backend.process_module(module)")
```

</details>

#### keeps SFFI process spec generation off the generic process_module name

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-UNIT
step("Follow the process spec from its builder through the exported workspace binding")
val workspace_src = file_read("src/compiler/90.tools/sffi_gen/sffi_gen_workspace.spl")
val process_src = file_read("src/compiler/90.tools/sffi_gen/specs/process_mod.spl")
val init_src = file_read("src/compiler/90.tools/sffi_gen/specs/__init__.spl")
expect(process_src).to_contain("fn sffi_process_module() -> ModuleSpec:\n    var builder = ModuleBuilder.start(\"process\")")
expect(init_src).to_contain("use process_mod (sffi_process_module)")
expect(init_src).to_contain("export sffi_process_module")
expect(init_src.contains("export process_module")).to_equal(false)
expect(workspace_src).to_contain("if crate_name == \"sffi_process\":\n        val process_spec = sffi_process_module()\n        return generate_module_source(process_spec)")
# Strip the intended call before testing its shorter suffix.
val other_calls = workspace_src.replace("sffi_process_module()", "")
expect(other_calls.contains("process_module()")).to_equal(false)
expect(process_src.contains("fn process_module() -> ModuleSpec:")).to_equal(false)
```

</details>

#### keeps VHDL codegen helpers off ambiguous array push calls

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-UNIT
step("keeps VHDL codegen helpers off ambiguous array push calls")
val src = file_read("src/compiler/80.driver/driver_compile_vhdl_codegen.spl")
expect(src).to_contain("body_lines = body_lines + [raw_line]")
expect(src).to_contain("ports = ports + [clock_port]")
expect(src).to_contain("sanitized = sanitized + [port_name]")
expect(src).to_not_contain("body_lines = body_lines.push(raw_line)")        expect(src).to_not_contain("ports = ports.push(clock_port)")        expect(src).to_not_contain("ports = ports.push(\"        ")        expect(src).to_not_contain("sanitized = sanitized.push(port_name)")
```

</details>

#### keeps EffectEnv dirty tracking off Set insert and clear

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-UNIT
step("keeps EffectEnv dirty tracking off Set insert and clear")
val src = file_read("src/compiler/00.common/effects.spl")
expect(src).to_contain("dirty: [Symbol]")
expect(src).to_contain("_effect_symbol_append_unique(self.dirty, sym)")
expect(src).to_contain("self.dirty = []")
expect(src).to_not_contain("dirty: Set<Symbol>")        expect(src).to_not_contain("self.dirty.insert(sym)")        expect(src).to_not_contain("self.dirty.clear()")
```

</details>

#### passes native-build driver inputs through fixed bootstrap slots

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-UNIT
step("Check CLI normalization and the eleven bootstrap slots consumed by source loading")
val cli_src = file_read("src/app/io/_CliCompile/compile_targets.spl")
val driver_src = file_read("src/compiler/80.driver/driver_source_pipeline_loading.spl")
expect(cli_src).to_contain("fn cli_native_build_add_bootstrap_input")
expect(cli_src).to_contain("options = cli_native_build_add_bootstrap_input(options, cf)")
expect(cli_src).to_contain("options = cli_native_build_add_bootstrap_input(options, source_dir)")
expect(cli_src).to_contain("options = cli_native_build_add_bootstrap_input(options, entry_point)")
expect(cli_src).to_contain("normalized = normalized.push(arg)")
expect(cli_src).to_contain("normalized = normalized.push(\"simple-core\")")
expect(cli_src.contains("bootstrap_input_0 = inputs[0]")).to_equal(false)
expect(cli_src.contains("cli_native_build_with_bootstrap_inputs")).to_equal(false)
expect(cli_src.contains("\n            normalized.push(")).to_equal(false)
expect(cli_src.contains("\n        normalized.push(arg)")).to_equal(false)
expect(cli_src).to_contain("result.bootstrap_input_count = slot + 1")
expect(driver_src).to_contain("if self.ctx.options.bootstrap_input_count > 0 and self.ctx.options.bootstrap_input_count <= 11:")
for slot in 0..11:
    expect(cli_src).to_contain("slot == {slot}:\n        result.bootstrap_input_{slot} = input_path")
    expect(driver_src).to_contain("if self.ctx.options.bootstrap_input_count > {slot}:\n                driver_inputs = driver_inputs + [self.ctx.options.bootstrap_input_{slot}]")
expect(driver_src).to_contain("else:\n            driver_inputs = self.ctx.options.input_files")
expect(driver_src).to_contain("val input_len = driver_inputs.len()")
expect(driver_src).to_contain("val input_path = driver_inputs[i]")
```

</details>

#### parses the explicit native-build entry from fixed bootstrap inputs

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-UNIT
step("Check explicit entry matching and refusal of a substitute during retained parsing")
val driver_src = file_read("src/compiler/80.driver/driver_source_parse_retained.spl")
expect(driver_src).to_contain("val requested_entry_match = native_entry != \"\" and\n                    driver_source_matches_entry(")
expect(driver_src).to_contain("self.ctx, source.path, source.module_name)")
expect(driver_src).to_contain("if (native_entry_closure or requested_entry_match or\n                    driver_source_matches_entry(")
expect(driver_src).to_contain("if native_entry != \"\" and not native_entry_closure:\n                        if not requested_entry_match:")
expect(driver_src).to_contain("refusing silent substitution\")\n                            return (self.ctx, false)")
```

</details>

#### collects unique driver sources and assigns entry and alias push results for native JIT

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-UNIT
step("Check deduplicated source appends and retained entry, alias and bulk source arrays")
val loading_src = file_read("src/compiler/80.driver/driver_source_pipeline_loading.spl")
val parse_src = file_read("src/compiler/80.driver/driver_source_parse_retained.spl")
val closure_src = file_read("src/compiler/80.driver/driver_entry_closure_core.spl")
expect(loading_src).to_contain("val source_key = s.path + \"::\" + s.module_name")
expect(loading_src).to_contain("if not seen_sources.contains_key(source_key):\n                    seen_sources[source_key] = true\n                    all_sources.append(s)")
expect(parse_src).to_contain("entry_sources = entry_sources.push(source)")
expect(closure_src).to_contain("aliases = aliases.push(SourceFile")
expect(closure_src).to_contain("for s in loaded:\n                result = result.push(s)")
expect(loading_src.contains("\n                    all_sources.push(s)")).to_equal(false)
expect(parse_src.contains("\n                    entry_sources.push(source)")).to_equal(false)
expect(closure_src.contains("\n        aliases.push(SourceFile")).to_equal(false)
expect(closure_src.contains("\n                result.push(s)")).to_equal(false)
```

</details>

#### assigns native-build entrypoint argv arrays after push for native JIT

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-UNIT
step("assigns native-build entrypoint argv arrays after push for native JIT")
val src = file_read("src/app/cli/native_build_main.spl")
expect(src).to_contain("args = args.push(raw_args[i])")
expect(src).to_not_contain("worker_args = worker_args.push(\"--mode=interpreter\")")        expect(src).to_contain("worker_args = worker_args.push(arg)")
expect(src).to_not_contain("\n        args.push(raw_args[i])")        expect(src).to_not_contain("\n        worker_args.push(arg)")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 12 |
| Active scenarios | 12 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

The following generation and scorecard predate the manual update for the 12 current scenarios.

- Canonical SPipe generation for source `c291c5eb9278bb48e60d9be72b9fd9b2153be2157cbd07ffe1942cc06098137f`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `c291c5eb9278bb48e60d9be72b9fd9b2153be2157cbd07ffe1942cc06098137f`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `c291c5eb9278bb48e60d9be72b9fd9b2153be2157cbd07ffe1942cc06098137f`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: test/01_unit/compiler/driver/native_build_jit_ambiguity_source_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/native_build_jit_ambiguity_source_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
test/01_unit/compiler/driver/native_build_jit_ambiguity_source_spec.spl:46:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps codegen cleanup owner-specific until seed receiver typing is retired' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/compiler/driver/native_build_jit_ambiguity_source_spec.spl:57:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps template instantiation progress tracking off Set mutation assignment' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/compiler/driver/native_build_jit_ambiguity_source_spec.spl:67:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps lazy linker instantiation progress tracking off Set mutation assignment' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
