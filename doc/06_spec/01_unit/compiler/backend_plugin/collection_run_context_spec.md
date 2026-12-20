# collection_run_context_spec

> Executable contract for the per-interpreter run context that owns program

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_run_context_spec

Executable contract for the per-interpreter run context that owns program

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/backend_plugin/collection_run_context_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable contract for the per-interpreter run context that owns program
arguments and the measurement ABI used by collection profiling. Maintainers of
the interpreter backend (`src/compiler/70.backend/backend/interpreter*`) and of
the collection capture channel read it to learn which extern calls the
interpreter answers itself, which it must leave to user code, and how advice
hooks wrap an owned extern.
## Operator workflow
Run `bin/simple test test/01_unit/compiler/backend_plugin/collection_run_context_spec.spl`.
Each scenario builds one or two `InterpreterBackendImpl` values with explicit
program arguments, calls `try_owned_run_abi` (or `call_hir_function` for the
advice scenario) and reads the result back; no file or network access is used.
## Compatibility and limitations
Only the interpreter backend is covered. The scenarios use the `rt_get_args`
extern owned by `lib.nogc_sync_mut.sffi.system` and the
`spl_collection_capture_*` externs owned by
`lib.nogc_sync_mut.sffi.collection_capture`; other externs and the native
backends are out of scope. The capture channel is process-scoped, so the
measurement scenario opens and finishes its own capture.
## Verification guidance and troubleshooting
A failure in the argument scenarios means one interpreter's program arguments
leaked into or replaced another's, or an empty or Unicode argument was dropped.
A failure in the ownership scenarios means a same-name user function or a
non-owner extern was answered by the interpreter. A failure in the advice
scenario means before, success or error hooks ran in the wrong combination.

## Scenarios

### interpreter collection run context

#### isolates empty and Unicode application arguments between interpreters

- Create an outer interpreter and an inner one whose arguments hold an empty string, Hangul text and a collection-target flag
- Read the inner interpreter's arguments through the owned rt_get_args ABI
   - Expected: args.len() equals `5)  # oracle: the inner interpreter was built with five program arguments`
   - Expected: args[1] equals `Value.String("")`
   - Expected: args[2] equals `Value.String("한글")`
   - Expected: args[4] equals `Value.String("--collection-target=application")`
- Read the outer interpreter's arguments and confirm the inner arguments did not leak into them


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create an outer interpreter and an inner one whose arguments hold an empty string, Hangul text and a collection-target flag")
val outer = InterpreterBackendImpl.with_program_args(["outer.spl", "unchanged"])
val inner = InterpreterBackendImpl.with_program_args(["inner.spl", "", "한글", "--", "--collection-target=application"])
step("Read the inner interpreter's arguments through the owned rt_get_args ABI")
val result = inner.try_owned_run_abi("rt_get_args", "lib.nogc_sync_mut.sffi.system", true, []).unwrap()
match result:
    case Ok(Value.Array(args)):
        expect(args.len()).to_equal(5)  # oracle: the inner interpreter was built with five program arguments
        expect(args[1]).to_equal(Value.String(""))
        expect(args[2]).to_equal(Value.String("한글"))
        expect(args[4]).to_equal(Value.String("--collection-target=application"))
    case _: fail("application arguments were not returned")
step("Read the outer interpreter's arguments and confirm the inner arguments did not leak into them")
match outer.try_owned_run_abi("rt_get_args", "lib.nogc_sync_mut.sffi.system", true, []).unwrap():
    case Ok(Value.Array(args)): expect(args.len()).to_equal(2)  # oracle: the outer interpreter was built with two program arguments
    case _: fail("outer arguments changed")
```

</details>

#### dispatches interpreted measurement calls into the shared capture channel

- Open a capture for one target on a fresh interpreter
- Report one collection size through the interpreted measurement ABI, then finish the capture and read its snapshot


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Open a capture for one target on a fresh interpreter")
val interpreter = InterpreterBackendImpl.new()
expect(collection_capture_begin("test-target")).to_be(true)
val site = Value.String("ast://interpreter/site#1")
val target = Value.String("test-target")
step("Report one collection size through the interpreted measurement ABI, then finish the capture and read its snapshot")
match interpreter.try_owned_run_abi("spl_collection_capture_note_size", "lib.nogc_sync_mut.sffi.collection_capture", true, [site, target, Value.Int(3)]).unwrap():
    case Ok(Value.Int(result)): expect(result).to_equal(1)  # oracle: the capture ABI returns 1 when the measurement was recorded
    case _: fail("measurement ABI was not called")
val snapshot = collection_capture_finish() ?? ""
expect(snapshot).to_contain("size_p95=3")
expect(snapshot).to_contain("target=test-target")
```

</details>

#### does not replace same-name user functions or non-owner externs

- Ask for rt_get_args as a same-name user function and as a non-owner extern


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Ask for rt_get_args as a same-name user function and as a non-owner extern")
val interpreter = InterpreterBackendImpl.with_program_args(["app.spl"])
expect(interpreter.try_owned_run_abi("rt_get_args", "app.user", true, [])).to_be_nil()
expect(interpreter.try_owned_run_abi("rt_get_args", "lib.nogc_sync_mut.sffi.system", false, [])).to_be_nil()
```

</details>

#### rejects malformed ABI arguments without changing outer arguments

- Pass a numeric target to the lookup measurement ABI, then read the interpreter arguments back


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pass a numeric target to the lookup measurement ABI, then read the interpreter arguments back")
val interpreter = InterpreterBackendImpl.with_program_args(["app.spl", "outer"])
match interpreter.try_owned_run_abi("spl_collection_capture_note_lookup", "lib.nogc_sync_mut.sffi.collection_capture", true, [Value.String("ast://a/b#1"), Value.Int(1), Value.Int(1)]).unwrap():
    case Err(_): ()
    case _: fail("numeric target was accepted")
match interpreter.try_owned_run_abi("rt_get_args", "lib.nogc_sync_mut.sffi.system", true, []).unwrap():
    case Ok(Value.Array(args)): expect(args[1]).to_equal(Value.String("outer"))
    case _: fail("context changed after failure")
```

</details>

#### runs before and success advice but preserves execution-error hook semantics

- Define three advice functions that add 1, 10 and 100 to an events counter and attach them as before, after-success and after-error hooks
- Call the owned extern with valid arguments so before and success advice run
   - Expected: env.lookup("events").unwrap() equals `Value.Int(11)`
- Call it again with an invalid argument so only before advice runs
   - Expected: env.lookup("events").unwrap() equals `Value.Int(12)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 38 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Define three advice functions that add 1, 10 and 100 to an events counter and attach them as before, after-success and after-error hooks")
val span = Span.empty()
var symbols = SymbolTable.new()
val id = symbols.define("rt_get_args", SymbolKind.Function, nil, span, Visibility.Public, false, Some("lib.nogc_sync_mut.sffi.system"))
var target = run_abi_advice_function(id, "rt_get_args", 1000)
target.is_extern = true
val before = run_abi_advice_function(SymbolId(id: 100), "before_args", 1)
val after = run_abi_advice_function(SymbolId(id: 101), "after_args", 10)
val error = run_abi_advice_function(SymbolId(id: 102), "error_args", 100)
var functions: Dict<SymbolId, HirFunction> = {}
functions[before.symbol] = before
functions[after.symbol] = after
functions[error.symbol] = error
val predicate = "execution ( * rt_get_args ( .. ) )"
val module = HirModule(name: "run_abi_hooks", path: "run_abi_hooks.spl", imports: [], exports: [], domain_blocks: [],
    symbols: symbols, functions: functions, classes: {}, structs: {}, enums: {}, bitfields: {}, traits: {}, impls: [],
    constants: {}, static_asserts: [], di_bindings: [], arch_rules: [], mock_decls: [], types: [],
    aop_advices: [
        HirAopAdvice(predicate_text: predicate, advice_function: "before_args", form: "before", priority: 1, span: span),
        HirAopAdvice(predicate_text: predicate, advice_function: "after_args", form: "after_success", priority: 1, span: span),
        HirAopAdvice(predicate_text: predicate, advice_function: "error_args", form: "after_error", priority: 1, span: span)
    ])
val interpreter = InterpreterBackendImpl.with_program_args(["app.spl"])
var env = Environment.new()
env.define("events", Value.Int(0))
val ctx = EvalContext(env: env, module: module, backend: interpreter, names: {}, fn_by_name: {}, has_fn_index: false, strict_mem: false)
step("Call the owned extern with valid arguments so before and success advice run")
match interpreter.call_hir_function(target, [], ctx):
    case Ok(_): ()
    case _: fail("owned extern did not succeed")
expect(env.lookup("events").unwrap()).to_equal(Value.Int(11))
step("Call it again with an invalid argument so only before advice runs")
match interpreter.call_hir_function(target, [Value.Int(1)], ctx):
    case Err(_): ()
    case _: fail("invalid extern arguments did not fail")
# The second call executes before advice; BackendError does not become
# a returned Value.Result and must not fire either after advice.
expect(env.lookup("events").unwrap()).to_equal(Value.Int(12))
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `e0799cf61f7e8926e46f35fa8086762234305acae97b5db6013edf2bd6b67085`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `e0799cf61f7e8926e46f35fa8086762234305acae97b5db6013edf2bd6b67085`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `e0799cf61f7e8926e46f35fa8086762234305acae97b5db6013edf2bd6b67085`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **91/100**; effective score: **91/100**; blockers: **0**.

SSpec documentization score: 91/100
source: 01_unit/compiler/backend_plugin/collection_run_context_spec.spl
mirror: doc/06_spec/01_unit/compiler/backend_plugin/collection_run_context_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=55 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/backend_plugin/collection_run_context_spec.spl:62:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'isolates empty and Unicode application arguments between interpreters' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/backend_plugin/collection_run_context_spec.spl:95:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'does not replace same-name user functions or non-owner externs' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/backend_plugin/collection_run_context_spec.spl:111:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'runs before and success advice but preserves execution-error hook semantics' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/backend_plugin/collection_run_context_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/backend_plugin/collection_run_context_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
