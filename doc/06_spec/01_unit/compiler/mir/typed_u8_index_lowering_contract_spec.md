# typed_u8_index_lowering_contract_spec

> Executable MIR contract for layout-neutral checked `[u8]` indexed reads.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# typed_u8_index_lowering_contract_spec

Executable MIR contract for layout-neutral checked `[u8]` indexed reads.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/typed_u8_index_lowering_contract_spec.spl` |
| Updated | 2026-08-26 |
| Generator | `simple spipe-docgen` (Simple) |

Executable MIR contract for layout-neutral checked `[u8]` indexed reads.

## Scenarios

### typed u8 indexed-load MIR ownership

#### uses one checked layout-neutral byte read without generic tag decoding

Byte reads call the checked byte getter once. They skip the generic getter, word getter and separate bounds check.

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val module = _lower_u8_index_source()
expect(_direct_call_count(module, "byte_at", "rt_bytes_u8_at")).to_equal(1)
expect(_direct_call_count(module, "byte_at", "rt_typed_words_u32_at")).to_equal(0)
expect(_direct_call_count(module, "byte_at", "rt_array_get")).to_equal(0)
expect(_intrinsic_count(module, "byte_at", "bounds_check")).to_equal(0)
```

</details>

#### keeps the checked u32 getter distinct from byte reads

Word reads call the u32 getter once and emit one bounds check. They skip the byte and generic getters.

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val module = _lower_u8_index_source()
expect(_direct_call_count(module, "word_at", "rt_bytes_u8_at")).to_equal(0)
expect(_direct_call_count(module, "word_at", "rt_typed_words_u32_at")).to_equal(1)
expect(_direct_call_count(module, "word_at", "rt_array_get")).to_equal(0)
expect(_intrinsic_count(module, "word_at", "bounds_check")).to_equal(1)
```

</details>

#### registers the exact runtime ABI and reserves the synthesized name

LLVM, Cranelift and WebAssembly must agree on the byte getter. Local symbols with the same spelling receive a private name.

<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val llvm_lib = file_read("src/plugins/backend_llvm_lib/llvm_lib_translate.spl")
val cranelift = file_read("src/compiler/70.backend/backend/cranelift_codegen_adapter.spl")
val llvm_text = file_read("src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl")
val wasm = file_read("src/plugins/backend_wasm/wasm/wasm_runtime.spl")
expect(llvm_lib).to_contain(
    'declare_fn(mod_, "rt_bytes_u8_at", llvm_function_type(i64_ty, [ptr_ty, i64_ty], false))')
expect(llvm_text).to_contain('declare i64 @rt_bytes_u8_at(ptr, i64)')
expect(llvm_text).to_contain(
    'self.remember_function_param_types("rt_bytes_u8_at", ["ptr", "i64"])')
expect(mir_runtime_owned_call_name("rt_bytes_u8_at")).to_equal(true)
expect(mir_runtime_owned_local_symbol("rt_bytes_u8_at")).to_equal("__simple_local_rt_bytes_u8_at")
expect(mir_runtime_owned_call_name("user_rt_bytes_u8_at")).to_equal(false)
expect(cranelift).to_contain('name == "rt_bytes_u8_at"')
expect(wasm).to_contain(
    "(import \\\"simple\\\" \\\"rt_bytes_u8_at\\\" (func $rt_bytes_u8_at (param i32 i32) (result i32)))")
```

</details>

#### keeps the byte result raw and never routes it through generic decode

The typed getter must return a cast of its raw result before generic tagged decoding.

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val source = file_read("src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl")
val getter = source.split("val getter_name = if typed_u8_runtime_read:")
expect(getter.len()).to_equal(2)
val typed = getter[1].split("return typed_value")
expect(typed.len()).to_be_greater_than(1)
expect(typed[0]).to_contain('"rt_bytes_u8_at"')
expect(typed[0]).to_contain("call_origin: MirCallOrigin.Runtime")
expect(typed[0]).to_contain("emit_cast(mir_operand_copy(getter_local), result_type)")
expect(typed[0].contains("decode_runtime_value")).to_be(false)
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

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-COMPILER`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `edb3eb4eb579e2b0ffb422a4c8b281e8db112c9cb37a898d9858d0b3b14ccf37`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `edb3eb4eb579e2b0ffb422a4c8b281e8db112c9cb37a898d9858d0b3b14ccf37`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `edb3eb4eb579e2b0ffb422a4c8b281e8db112c9cb37a898d9858d0b3b14ccf37`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **86/100**; effective score: **86/100**; blockers: **0**.

SSpec documentization score: 86/100
source: test/01_unit/compiler/mir/typed_u8_index_lowering_contract_spec.spl
mirror: doc/06_spec/01_unit/compiler/mir/typed_u8_index_lowering_contract_spec.md (current)
findings: 6 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/mir/typed_u8_index_lowering_contract_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/mir/typed_u8_index_lowering_contract_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, scope, assumptions/preconditions, primary workflow, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
test/01_unit/compiler/mir/typed_u8_index_lowering_contract_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 6 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
test/01_unit/compiler/mir/typed_u8_index_lowering_contract_spec.spl:60:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'uses one checked layout-neutral byte read without generic tag decoding' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/compiler/mir/typed_u8_index_lowering_contract_spec.spl:68:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps the checked u32 getter distinct from byte reads' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/compiler/mir/typed_u8_index_lowering_contract_spec.spl:76:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'registers the exact runtime ABI and reserves the synthesized name' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
