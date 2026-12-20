# `resource` MIR-interpreter drop parity -- WP-I acceptance

> Purpose: the behavior asserted in this spec  Audience: engineers reading this spec to confirm the behavior still holds.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# `resource` MIR-interpreter drop parity -- WP-I acceptance

Purpose: the behavior asserted in this spec  Audience: engineers reading this spec to confirm the behavior still holds.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Plan | doc/03_plan/language/resource/resource_parallel_agent_plan_2026-08-06.md (WP-I) |
| Source | `test/01_unit/compiler/resource/resource_interp_drop_spec.spl` |
| Updated | 2026-12-15 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: the behavior asserted in this spec  Audience: engineers reading this spec to confirm the behavior still holds.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/resource/resource_interp_drop_spec.spl`.
2. Every scenario must pass; a failure is a regression in the behavior under test.

## Compatibility and limitations

Covers the behavior asserted here; platform-specific behavior is out of scope.

## Scenarios

### WP-I: MIR interpreter executes MirInstKind.Drop directly

#### treats a bare Drop instruction as a no-op, not an unsupported operation

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- treats a bare Drop instruction as a no-op, not an unsupported operation


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-COMPILER
step("treats a bare Drop instruction as a no-op, not an unsupported operation")
var interp = MirInterpreter.create()
val err = interp.execute_instruction(drop_local_inst(1))
expect(err).to_be_nil()
```

</details>

### WP-I: MIR interpreter executes a lowered resource-param function containing Drop

#### runs a function with an owned resource param (implicit scope-end drop) to completion

- runs a function with an owned resource param (implicit scope-end drop) to completion
   - Expected: ret.unwrap() equals `42`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-COMPILER
step("runs a function with an owned resource param (implicit scope-end drop) to completion")
val (table, res_sym) = setup()
val fn_ = make_fn([resource_param(SymbolId(id: 1), res_sym)], [], int_lit(42, 10), 5)
var lowering = MirLowering.new(table)
val fn_result = lowering.lower_function(fn_)
val close_model = make_release_model(table)

var interp = MirInterpreter.create()
interp.set_function_table({"rt_res_close": close_model})
val (ret, err) = interp.execute_function(fn_result)
expect(err).to_be_nil()
expect(ret.unwrap()).to_equal(42)
```

</details>

#### runs a function whose `.close()` lowers to a consuming Drop to completion

- runs a function whose `.close()` lowers to a consuming Drop to completion
   - Expected: ret.unwrap() equals `7`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-COMPILER
step("runs a function whose `.close()` lowers to a consuming Drop to completion")
val (table, res_sym) = setup()
val a_sym = SymbolId(id: 1)
val close_stmt = HirStmt(kind: HirStmtKind.Expr(HirExpr(kind: HirExprKind.MethodCall(var_read(a_sym, 10), "close", [], MethodResolution.Unresolved), has_type_: false, type_: i64_type(), span: mk_span(10))), span: mk_span(10))
val fn_ = make_fn([resource_param(a_sym, res_sym)], [close_stmt], int_lit(7, 12), 5)
var lowering = MirLowering.new(table)
val fn_result = lowering.lower_function(fn_)
val close_model = make_release_model(table)

var interp = MirInterpreter.create()
interp.set_function_table({"rt_res_close": close_model})
val (ret, err) = interp.execute_function(fn_result)
expect(err).to_be_nil()
expect(ret.unwrap()).to_equal(7)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/language/resource/resource_parallel_agent_plan_2026-08-06.md (WP-I)`


</details>

## Provenance

Source: `test/01_unit/compiler/resource/resource_interp_drop_spec.spl`; SHA-256: `938246d16428499b547dd94eeba37ae613c8df37f18604da672035546032c313`.
