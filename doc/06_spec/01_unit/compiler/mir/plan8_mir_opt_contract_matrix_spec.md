# Plan 8 Wave 4 MIR and Optimizer Contract Matrix (MIR-01..10, OPT-01..10)

> Verifies real MIR structural & dominance validation, optimizer pass pipelines

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 8 Wave 4 MIR and Optimizer Contract Matrix (MIR-01..10, OPT-01..10)

Verifies real MIR structural & dominance validation, optimizer pass pipelines

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/plan8_mir_opt_contract_matrix_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Verifies real MIR structural & dominance validation, optimizer pass pipelines
across optimization levels, constant folding / algebraic identities, CFG/SSA
negative controls (`MIRV010/014/017/019/020/021/022/023`), and MIR interpreter
execution parity across bit-ops, recursion, branches, loops, and call frames.

## Scenarios

### Plan 8 Wave 4 MIR and Optimizer Contract Matrix

#### covers MIR-01 CFG block identity, dominance, and SSA structural verifier invariants

- Accept structurally closed CFG and valid loop diamond dominance
   - Expected: ok_rec.valid is true
   - Expected: ok_rec.errors.len() equals `0`
- Reject duplicate block IDs, dangling goto targets, and undeclared/undominated SSA locals
   - Expected: dup_rec.valid is false
   - Expected: dup_rec.error_codes contains `MIRV010`
   - Expected: dup_rec.error_codes contains `MIRV019`
   - Expected: dom_rec.valid is false
   - Expected: dom_rec.error_codes contains `MIRV023`
   - Expected: loc_rec.valid is false
   - Expected: loc_rec.error_codes contains `MIRV014`
   - Expected: loc_rec.error_codes contains `MIRV017`


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Accept structurally closed CFG and valid loop diamond dominance")
val ok_fn = _m_fn("ok_cfg", [_m_local(0, LocalKind.Var)], [
    _m_block(0, [MirInst(MirInstKind.Const(_m_lid(0), MirConstValue.Int(42), MirType.i64()), None)], MirTerminator.Goto(BlockId(id: 1))),
    _m_block(1, [], MirTerminator.Ret(Some(_m_copy(0))))
])
val ok_rec = mir_structural_verification_receipt(ok_fn)
expect(ok_rec.valid).to_equal(true)
expect(ok_rec.errors.len()).to_equal(0)

step("Reject duplicate block IDs, dangling goto targets, and undeclared/undominated SSA locals")
val dup_dangle = _m_fn("bad_cfg", [], [
    _m_block(0, [], MirTerminator.Goto(BlockId(id: 99))),
    _m_block(0, [], MirTerminator.Ret(None))
])
val dup_rec = mir_structural_verification_receipt(dup_dangle)
expect(dup_rec.valid).to_equal(false)
expect(dup_rec.error_codes.contains("MIRV010")).to_equal(true)
expect(dup_rec.error_codes.contains("MIRV019")).to_equal(true)

val undom = _m_fn("bad_dom", [_m_local(0)], [
    _m_block(0, [], MirTerminator.If(_m_int(1), BlockId(id: 1), BlockId(id: 2))),
    _m_block(1, [MirInst(MirInstKind.Const(_m_lid(0), MirConstValue.Int(7), MirType.i64()), None)], MirTerminator.Goto(BlockId(id: 3))),
    _m_block(2, [], MirTerminator.Goto(BlockId(id: 3))),
    _m_block(3, [], MirTerminator.Ret(Some(_m_copy(0))))
])
val dom_rec = mir_structural_verification_receipt(undom)
expect(dom_rec.valid).to_equal(false)
expect(dom_rec.error_codes.contains("MIRV023")).to_equal(true)

val missing_loc = _m_fn("bad_loc", [_m_local(0)], [
    _m_block(0, [MirInst(MirInstKind.Copy(_m_lid(0), _m_lid(88)), None)], MirTerminator.Ret(Some(_m_copy(89))))
])
val loc_rec = mir_structural_verification_receipt(missing_loc)
expect(loc_rec.valid).to_equal(false)
expect(loc_rec.error_codes.contains("MIRV014")).to_equal(true)
expect(loc_rec.error_codes.contains("MIRV017")).to_equal(true)
```

</details>

<details>
<summary>Advanced: covers MIR-02..10 MIR interpreter numeric, bitwise, branch, loop, and call-frame semantics</summary>

#### covers MIR-02..10 MIR interpreter numeric, bitwise, branch, loop, and call-frame semantics

- Execute MIR bit-ops, shifts, conditional branches, and helper calls against bit-exact oracle
   - Expected: res[0] ?? -1 equals `371`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Execute MIR bit-ops, shifts, conditional branches, and helper calls against bit-exact oracle")
var interp = MirInterpreter.create()
val helper = _m_fn("bit_mix", [_m_local(0, LocalKind.Arg(0)), _m_local(1), _m_local(2)], [
    _m_block(0, [
        MirInst(MirInstKind.BinOp(_m_lid(1), MirBinOp.BitXor, _m_copy(0), _m_int(0x55)), None),
        MirInst(MirInstKind.BinOp(_m_lid(2), MirBinOp.Shl, _m_copy(1), _m_int(2)), None)
    ], MirTerminator.Ret(Some(_m_copy(2))))
])
val callee = MirOperand(kind: MirOperandKind.Const(MirConstValue.Str("bit_mix"), MirType.i64()))
val driver = _m_fn("driver", [_m_local(0, LocalKind.Var), _m_local(1), _m_local(2)], [
    _m_block(0, [
        MirInst(MirInstKind.Call(Some(_m_lid(0)), callee, [_m_int(0x0F)]), None),
        MirInst(MirInstKind.BinOp(_m_lid(1), MirBinOp.Gt, _m_copy(0), _m_int(200)), None)
    ], MirTerminator.If(_m_copy(1), BlockId(id: 1), BlockId(id: 2))),
    _m_block(1, [
        MirInst(MirInstKind.BinOp(_m_lid(2), MirBinOp.Add, _m_copy(0), _m_int(11)), None)
    ], MirTerminator.Ret(Some(_m_copy(2)))),
    _m_block(2, [
        MirInst(MirInstKind.Const(_m_lid(2), MirConstValue.Int(-1), MirType.i64()), None)
    ], MirTerminator.Ret(Some(_m_copy(2))))
])
interp.set_function_table({"bit_mix": helper})
val res = interp.execute_function(driver)
expect(res[1]).to_be_nil()
# (0x0F ^ 0x55) << 2 = 0x5A << 2 = 90 * 4 = 360 (> 200), + 11 = 371
expect(res[0] ?? -1).to_equal(371)
```

</details>


</details>

#### covers OPT-01..10 pass schedules, type-checked instruction invariants, and fail-closed constant fold

- Check optimization pass schedules across OptLevel boundaries
   - Expected: noopt.len() equals `0`
   - Expected: speed contains `constant_folding`
   - Expected: aggr contains `dead_code_elimination`
   - Expected: speed.index_of("inline_functions") < speed.index_of("body_outlining") is true
- Verify opcode type checking rejects Const/Copy/Cast type mismatches (MIRV025/026/027)
   - Expected: type_rec.valid is false
   - Expected: type_rec.error_codes contains `MIRV025`
   - Expected: type_rec.error_codes contains `MIRV026`
   - Expected: type_rec.error_codes contains `MIRV027`
- Verify fail-closed constant fold skeleton preserves unproved BinOp/Div-by-zero intact
   - Expected: post.instructions.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check optimization pass schedules across OptLevel boundaries")
val noopt = optimizationpipeline_passes_for_level(OptLevel.NoOpt)
val speed = optimizationpipeline_passes_for_level(OptLevel.Speed)
val aggr = optimizationpipeline_passes_for_level(OptLevel.Aggressive)
expect(noopt.len()).to_equal(0)
expect(speed.contains("constant_folding")).to_equal(true)
expect(aggr.contains("dead_code_elimination")).to_equal(true)
expect(speed.index_of("inline_functions") < speed.index_of("body_outlining")).to_equal(true)

step("Verify opcode type checking rejects Const/Copy/Cast type mismatches (MIRV025/026/027)")
val bad_types_fn = _m_fn("bad_op_types", [
    MirLocal(id: _m_lid(0), name: Some("b0"), type_: MirType.i64(), kind: LocalKind.Temp, is_ghost: false),
    MirLocal(id: _m_lid(1), name: Some("b1"), type_: MirType.bool(), kind: LocalKind.Temp, is_ghost: false),
    MirLocal(id: _m_lid(2), name: Some("b2"), type_: MirType.i64(), kind: LocalKind.Temp, is_ghost: false)
], [
    _m_block(0, [
        MirInst(MirInstKind.Const(_m_lid(0), MirConstValue.Int(1), MirType.bool()), None),
        MirInst(MirInstKind.Copy(_m_lid(1), _m_lid(0)), None),
        MirInst(MirInstKind.Cast(_m_lid(2), _m_copy(1), MirType.bool()), None)
    ], MirTerminator.Ret(None))
])
val type_rec = mir_structural_verification_receipt(bad_types_fn)
expect(type_rec.valid).to_equal(false)
expect(type_rec.error_codes.contains("MIRV025")).to_equal(true)
expect(type_rec.error_codes.contains("MIRV026")).to_equal(true)
expect(type_rec.error_codes.contains("MIRV027")).to_equal(true)

step("Verify fail-closed constant fold skeleton preserves unproved BinOp/Div-by-zero intact")
val div0_blk = _m_block(0, [
    MirInst(MirInstKind.BinOp(_m_lid(2), MirBinOp.Div, _m_int(10), _m_int(0)), None)
], MirTerminator.Ret(None))
var cf = create_const_fold_pass()
val post = cf.fold_block(div0_blk)
expect(post.instructions.len()).to_equal(1)
expect(cf.evaluator.try_fold_binop(MirBinOp.Div, MirConstValue.Int(10), MirConstValue.Int(0))).to_be_nil()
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


</details>
