# MIR AOP injection: where an advice call lands in a MIR function

> Purpose: document and pin `src/compiler/50.mir/mir_aop_injection.spl`, the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 17 | 17 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# MIR AOP injection: where an advice call lands in a MIR function

Purpose: document and pin `src/compiler/50.mir/mir_aop_injection.spl`, the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/aop_injection_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: document and pin `src/compiler/50.mir/mir_aop_injection.spl`, the
pass that turns woven advice requests into real MIR `Call` instructions.
An `AdviceCallInfo` (join-point kind, advice name, form, block and
instruction coordinate) becomes a `StaticAspectPlacementV1`; the checked
weave validates every placement against the ORIGINAL function before any
rewrite, then inserts instruction advice in descending coordinate order,
exit advice in source order, and entry advice last, so earlier coordinates
never shift. Around/proceed is reserved and always refused. Field-access
attribute sites (`get(...)`/`set(...)` selectors over `MirModule.attr_sites`)
are collected into the same placements.

Scope: static placement and insertion only. Selector matching belongs to
`compiler.frontend.core.aop`, and lowering source to MIR is out of scope here.

Audience: compiler engineers working on static AOP weaving and the AW-0
aspect coverage gate, and reviewers who need to know which advice request
is refused and where an accepted one is inserted.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/mir/aop_injection_spec.spl`.
2. Measure decision/condition coverage with
   `SIMPLE_EXECUTION_MODE=interpreter SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<f> <seed> run <this spec>`
   (doc/07_guide/infra/testing/coverage.md).

## Lifecycle

Research: doc/01_research/local/dir_tldr_aspect.md
Plan: doc/03_plan/compiler/aspect_cache/aspect_tldr_async_trace_plan.md (AW-0)
Architecture: doc/04_architecture/compiler/aspect_dynload/typed_facet_pipeline_2026-08-22.md
Design: doc/05_design/compiler/cache/aspect_tldr_async_trace.md

## Assumptions and preconditions

The advice requests come from the AOP weaver with coordinates that name the
ORIGINAL, un-woven function; the function has a declared entry block. The
pass is pure: it returns a new function and never mutates its input.

## Compatibility and limitations

Unsupported: around/proceed advice, and an error outcome at an instruction
or error-edge join point; both fail with an `AOP-E-PLACEMENT` message and
leave the function unchanged. Fixtures are hand-built MIR functions, not
lowered source.

## Verification guidance and troubleshooting

A placement failure names its cause in the `Err` text. If an advice name
appears in the wrong order, compare it with the descending-coordinate rule
above: same-anchor advice keeps source order, and an after-insert at an
anchor is applied before a before-insert at the same anchor.

Requirement ids: REQ-AOP-MIRINJ-001 (classification and accounting),
REQ-AOP-MIRINJ-002 (advice call to static placement), REQ-AOP-MIRINJ-003
(checked insertion), REQ-AOP-MIRINJ-004 (field-access attribute sites).

## Scenarios

### MIR advice injection: classification and accounting

#### classifies calls, stores, field writes, comparisons and arithmetic for join-point matching

- Classify one instruction kind of each family
- Observe each family maps to its join-point tag
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: classify_mir_inst_kind(callee.kind) equals `call`
   - Expected: classify_mir_inst_kind(MirInstKind.Store(local(0), int_const(1))) equals `assignment`
   - Expected: classify_mir_inst_kind(set_field().kind) equals `assignment`
   - Expected: classify_mir_inst_kind(MirInstKind.BinOp(LocalId(0), MirBinOp.Eq, int_const(1), int_const(2))) equals `comparison`
   - Expected: classify_mir_inst_kind(MirInstKind.BinOp(LocalId(0), MirBinOp.Add, int_const(1), int_const(2))) equals `arithmetic`
   - Expected: classify_mir_inst_kind(MirInstKind.Nop) equals `other`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-001
step("Classify one instruction kind of each family")
val callee = make_advice_call_inst("f")
step("Observe each family maps to its join-point tag")
expect(classify_mir_inst_kind(callee.kind)).to_equal("call")
expect(classify_mir_inst_kind(MirInstKind.Store(local(0), int_const(1)))).to_equal("assignment")
expect(classify_mir_inst_kind(set_field().kind)).to_equal("assignment")
expect(classify_mir_inst_kind(MirInstKind.BinOp(LocalId(0), MirBinOp.Eq, int_const(1), int_const(2)))).to_equal("comparison")
expect(classify_mir_inst_kind(MirInstKind.BinOp(LocalId(0), MirBinOp.Add, int_const(1), int_const(2)))).to_equal("arithmetic")
expect(classify_mir_inst_kind(MirInstKind.Nop)).to_equal("other")
```

</details>

#### builds a void advice call and describes blocks for the weaver

- Make an advice call and describe an empty and a one-instruction block list
- Observe the call has no destination and no arguments, and each instruction is described in order
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: dest.is_none() is true
   - Expected: args.len() equals `0)  # oracle: advice functions are void -> void`
   - Expected: extract_mir_block_info([]).len() equals `0)  # oracle: no blocks in, no descriptions out`
   - Expected: infos[0].id equals `3)  # oracle: the block id given above`
   - Expected: infos[0].instruction_kinds[0].kind_tag equals `call`
   - Expected: infos[0].instruction_kinds[1].kind_tag equals `other`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-001
step("Make an advice call and describe an empty and a one-instruction block list")
val inst = make_advice_call_inst("my_advice")
val infos = extract_mir_block_info([block(3, [inst, nop()], MirTerminator.Ret(None))])
step("Observe the call has no destination and no arguments, and each instruction is described in order")
match inst.kind:
    case MirInstKind.Call(dest, _, args):
        expect(dest.is_none()).to_equal(true)
        expect(args.len()).to_equal(0)  # oracle: advice functions are void -> void
    case _:
        fail("expected an injected MIR call")
expect(extract_mir_block_info([]).len()).to_equal(0)  # oracle: no blocks in, no descriptions out
expect(infos[0].id).to_equal(3)  # oracle: the block id given above
expect(infos[0].instruction_kinds[0].kind_tag).to_equal("call")
expect(infos[0].instruction_kinds[1].kind_tag).to_equal("other")
```

</details>

#### counts requested and woven advices for generation manifests

- Reset the accounting for three requested advices and record two weaves
- Observe the requested count and the accumulated woven count
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: fresh equals `0)  # oracle: reset clears the woven count`
   - Expected: aop_advices_requested() equals `3)  # oracle: the reset argument`
   - Expected: aop_weave_count() equals `3)  # oracle: 2 + 1 recorded weaves`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-001
step("Reset the accounting for three requested advices and record two weaves")
aop_weave_accounting_reset(3)
val fresh = aop_weave_count()
aop_weave_accounting_add(2)
aop_weave_accounting_add(1)
step("Observe the requested count and the accumulated woven count")
expect(fresh).to_equal(0)  # oracle: reset clears the woven count
expect(aop_advices_requested()).to_equal(3)  # oracle: the reset argument
expect(aop_weave_count()).to_equal(3)  # oracle: 2 + 1 recorded weaves
```

</details>

### MIR advice injection: advice call to static placement

#### maps execution advice to entry, success-exit and error-exit placements

- Convert before, after-success and after-error execution advice
- Observe one placement kind per form
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: b.kind == AspectPlacementKindV1.Before is true
   - Expected: s.kind == AspectPlacementKindV1.AfterSuccess is true
   - Expected: e.kind == AspectPlacementKindV1.AfterError is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-002
step("Convert before, after-success and after-error execution advice")
val b = aspect_static_placement_v1(call(JoinPointKind.Execution, "a", AdviceForm.Before, 0, 0)).unwrap()
val s = aspect_static_placement_v1(call(JoinPointKind.Execution, "a", AdviceForm.AfterSuccess, 0, 0)).unwrap()
val e = aspect_static_placement_v1(call(JoinPointKind.Execution, "a", AdviceForm.AfterError, 0, 0)).unwrap()
step("Observe one placement kind per form")
expect(b.kind == AspectPlacementKindV1.Before).to_equal(true)
expect(s.kind == AspectPlacementKindV1.AfterSuccess).to_equal(true)
expect(e.kind == AspectPlacementKindV1.AfterError).to_equal(true)
```

</details>

#### places call, assignment and field advice at the instruction, before or after it

- Convert before and after-success advice for every instruction join point
- Observe both are instruction placements that keep the coordinate, differing only in side
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: before.kind == AspectPlacementKindV1.AtInstruction is true
   - Expected: before.before is true
   - Expected: after.before is false
   - Expected: after.block_id equals `2)  # oracle: the block coordinate given above`
   - Expected: after.instruction_index equals `1)  # oracle: the instruction coordinate given above`
   - Expected: seen equals `4)  # oracle: four instruction join-point kinds were checked`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-002
step("Convert before and after-success advice for every instruction join point")
var seen = 0
for kind in [JoinPointKind.FunctionCall, JoinPointKind.VariableAssignment, JoinPointKind.FieldGet, JoinPointKind.FieldSet]:
    val before = aspect_static_placement_v1(call(kind, "a", AdviceForm.Before, 2, 1)).unwrap()
    val after = aspect_static_placement_v1(call(kind, "a", AdviceForm.AfterSuccess, 2, 1)).unwrap()
    step("Observe both are instruction placements that keep the coordinate, differing only in side")
    expect(before.kind == AspectPlacementKindV1.AtInstruction).to_equal(true)
    expect(before.before).to_equal(true)
    expect(after.before).to_equal(false)
    expect(after.block_id).to_equal(2)  # oracle: the block coordinate given above
    expect(after.instruction_index).to_equal(1)  # oracle: the instruction coordinate given above
    seen = seen + 1
expect(seen).to_equal(4)  # oracle: four instruction join-point kinds were checked
```

</details>

#### rejects around advice, error outcomes at instructions, and unsupported join points

- Convert advice that has no static placement
- Observe each is refused with its own reason
   - Exec capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-002
step("Convert advice that has no static placement")
val around = aspect_static_placement_v1(call(JoinPointKind.Execution, "a", AdviceForm.Around, 0, 0))
val edge = aspect_static_placement_v1(call(JoinPointKind.Error, "a", AdviceForm.AfterError, 0, 0))
val decision = aspect_static_placement_v1(call(JoinPointKind.Decision, "a", AdviceForm.Before, 0, 0))
step("Observe each is refused with its own reason")
expect(around.unwrap_err()).to_contain("around/proceed is not implemented")
expect(edge.unwrap_err()).to_contain("instruction error edge is unavailable")
expect(decision.unwrap_err()).to_contain("unsupported join point")
for kind in [JoinPointKind.FunctionCall, JoinPointKind.VariableAssignment, JoinPointKind.FieldGet, JoinPointKind.FieldSet]:
    expect(aspect_static_placement_v1(call(kind, "a", AdviceForm.AfterError, 0, 0)).unwrap_err()).to_contain("instruction error outcome is unavailable")
```

</details>

### MIR advice injection: checked insertion

#### inserts entry advice first, success advice before return and error advice before abort

- Weave before, after-success and after-error execution advice into a function with a return and an abort exit
- Observe the abort block gets only the error advice and the entry block gets entry and success advice
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: names(woven.blocks[0]) equals `["error"]`
   - Expected: names(woven.blocks[1]) equals `["before", "original", "original", "success"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-003
step("Weave before, after-success and after-error execution advice into a function with a return and an abort exit")
val result = WeavingResult(join_points_woven: 3, advices_inserted: 3, advice_calls: [
    call(JoinPointKind.Execution, "before", AdviceForm.Before, 0, 0),
    call(JoinPointKind.Execution, "success", AdviceForm.AfterSuccess, 0, 0),
    call(JoinPointKind.Execution, "error", AdviceForm.AfterError, 0, 0)], diagnostics: [])
val woven = apply_weaving_result_checked_v1(two_exit_fn(), result).unwrap()
step("Observe the abort block gets only the error advice and the entry block gets entry and success advice")
expect(names(woven.blocks[0])).to_equal(["error"])
expect(names(woven.blocks[1])).to_equal(["before", "original", "original", "success"])
```

</details>

#### keeps original instruction anchors and same-slot order across blocks

- Weave instruction advice at both instructions of the entry block and at the abort block
- Observe every advice sits at its original anchor in source order
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: names(woven.blocks[0]) equals `["original", "other_block"]`
   - Expected: names(woven.blocks[1]) equals `["first", "second", "original", "after", "later", "original"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-003
step("Weave instruction advice at both instructions of the entry block and at the abort block")
val f = mir_fn("target", 1, [block(9, [nop()], MirTerminator.Abort("failed")),
    block(4, [nop(), nop()], MirTerminator.Ret(None))], 4)
val result = WeavingResult(join_points_woven: 5, advices_inserted: 5, advice_calls: [
    call(JoinPointKind.FunctionCall, "first", AdviceForm.Before, 4, 0),
    call(JoinPointKind.FunctionCall, "second", AdviceForm.Before, 4, 0),
    call(JoinPointKind.FunctionCall, "after", AdviceForm.AfterSuccess, 4, 0),
    call(JoinPointKind.FunctionCall, "later", AdviceForm.Before, 4, 1),
    call(JoinPointKind.VariableAssignment, "other_block", AdviceForm.AfterSuccess, 9, 0)], diagnostics: [])
val woven = apply_weaving_result(f, result)
step("Observe every advice sits at its original anchor in source order")
expect(names(woven.blocks[0])).to_equal(["original", "other_block"])
expect(names(woven.blocks[1])).to_equal(["first", "second", "original", "after", "later", "original"])
```

</details>

#### refuses invalid coordinates, empty advice and a missing entry block before rewriting

- Weave advice at a missing instruction, a negative index, an unknown block, with an empty name, and before an absent entry
- Observe every request is refused and the original function is unchanged
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: names(f.blocks[1]) equals `["original", "original"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-003
step("Weave advice at a missing instruction, a negative index, an unknown block, with an empty name, and before an absent entry")
val f = two_exit_fn()
val past = apply_weaving_result_checked_v1(f, one(call(JoinPointKind.FunctionCall, "a", AdviceForm.Before, 4, 2)))
val negative = apply_weaving_result_checked_v1(f, one(call(JoinPointKind.FunctionCall, "a", AdviceForm.Before, 4, -1)))
val unknown = apply_weaving_result_checked_v1(f, one(call(JoinPointKind.FunctionCall, "a", AdviceForm.Before, 7, 0)))
val empty = apply_weaving_result_checked_v1(f, one(call(JoinPointKind.Execution, "", AdviceForm.Before, 0, 0)))
val no_entry = mir_fn("target", 1, [block(9, [], MirTerminator.Ret(None))], 4)
val missing = apply_weaving_result_checked_v1(no_entry, one(call(JoinPointKind.Execution, "a", AdviceForm.Before, 0, 0)))
step("Observe every request is refused and the original function is unchanged")
expect(past.unwrap_err()).to_contain("invalid original instruction coordinate")
expect(negative.unwrap_err()).to_contain("invalid original instruction coordinate")
expect(unknown.unwrap_err()).to_contain("invalid original instruction coordinate")
expect(empty.unwrap_err()).to_contain("empty advice")
expect(missing.unwrap_err()).to_contain("missing entry block")
expect(names(f.blocks[1])).to_equal(["original", "original"])
```

</details>

#### applies each placement kind directly and refuses a hand-built around placement

- Apply instruction, success and error placements one at a time, then an around placement
- Observe each placement edits only its own blocks and around is refused
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: names(at.blocks[0]) equals `[]`
   - Expected: names(at.blocks[1]) equals `["original", "original", "at"]`
   - Expected: names(ok.blocks[0]) equals `[]`
   - Expected: names(bad.blocks[0]) equals `["bad"]`
   - Expected: names(bad.blocks[1]) equals `["original", "original"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-003
step("Apply instruction, success and error placements one at a time, then an around placement")
val f = two_exit_fn()
val at = placement(AspectPlacementKindV1.AtInstruction, "at", 4, 1, false).apply(f).unwrap()
val ok = placement(AspectPlacementKindV1.AfterSuccess, "ok", 0, 0, true).apply(f).unwrap()
val bad = placement(AspectPlacementKindV1.AfterError, "bad", 0, 0, true).apply(f).unwrap()
val around = placement(AspectPlacementKindV1.Around, "around", 0, 0, true).apply(f)
step("Observe each placement edits only its own blocks and around is refused")
expect(names(at.blocks[0])).to_equal([])
expect(names(at.blocks[1])).to_equal(["original", "original", "at"])
expect(names(ok.blocks[0])).to_equal([])
expect(names(bad.blocks[0])).to_equal(["bad"])
expect(names(bad.blocks[1])).to_equal(["original", "original"])
expect(around.unwrap_err()).to_contain("around/proceed is not implemented")
```

</details>

#### keeps the legacy entry helpers total on a function without blocks

- Run the legacy before and around helpers on an empty and on a two-block function
- Observe the empty function is returned unchanged and around pre-hooks the first block only
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: inject_before_advice(empty, "x").blocks.len() equals `0)  # oracle: nothing to insert into`
   - Expected: inject_around_advice(empty, "x").blocks.len() equals `0)  # oracle: nothing to insert into`
   - Expected: names(around.blocks[0]) equals `["pre"]`
   - Expected: names(around.blocks[1]) equals `["original", "original"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-003
step("Run the legacy before and around helpers on an empty and on a two-block function")
val empty = mir_fn("empty", 2, [], 0)
val f = two_exit_fn()
val around = inject_around_advice(f, "pre")
step("Observe the empty function is returned unchanged and around pre-hooks the first block only")
expect(inject_before_advice(empty, "x").blocks.len()).to_equal(0)  # oracle: nothing to insert into
expect(inject_around_advice(empty, "x").blocks.len()).to_equal(0)  # oracle: nothing to insert into
expect(names(around.blocks[0])).to_equal(["pre"])
expect(names(around.blocks[1])).to_equal(["original", "original"])
```

</details>

### MIR advice injection: field-access attribute sites

#### turns read, write and read-modify-write sites into field advice at the matching instruction

- Collect advice for a read and a write site of run_eval, whose block reads then writes a field
- Observe get advice at the field read, set advice at the field write, and both for read-modify-write
   - Exec capture: after_step
   - Evidence: execution result verified by 9 expected checks
   - Expected: calls.len() equals `2)  # oracle: one get rule matches the read, one set rule the write`
   - Expected: calls[0].advice_function equals `on_get`
   - Expected: calls[0].join_point_kind equals `JoinPointKind.FieldGet`
   - Expected: calls[0].instruction_index equals `1)  # oracle: the GetField is the second instruction`
   - Expected: calls[1].advice_function equals `on_set`
   - Expected: calls[1].join_point_kind equals `JoinPointKind.FieldSet`
   - Expected: calls[1].instruction_index equals `2)  # oracle: the SetField is the third instruction`
   - Expected: rmw.len() equals `2)  # oracle: a read-modify-write matches both field rules`
   - Expected: rmw[1].instruction_index equals `2)  # oracle: the set side anchors on the SetField`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-004
step("Collect advice for a read and a write site of run_eval, whose block reads then writes a field")
val f = mir_fn("run_eval", 1, [block(0, [nop(), get_field(), set_field()], MirTerminator.Ret(None))], 0)
val calls = mir_collect_attr_site_calls_v1(f, "compiler.ast",
    [site(HirAttrAccessKindV1.Read, "run_eval"), site(HirAttrAccessKindV1.Write, "run_eval")], field_rules())
val rmw = mir_collect_attr_site_calls_v1(f, "compiler.ast", [site(HirAttrAccessKindV1.ReadModifyWrite, "run_eval")], field_rules())
step("Observe get advice at the field read, set advice at the field write, and both for read-modify-write")
expect(calls.len()).to_equal(2)  # oracle: one get rule matches the read, one set rule the write
expect(calls[0].advice_function).to_equal("on_get")
expect(calls[0].join_point_kind).to_equal(JoinPointKind.FieldGet)
expect(calls[0].instruction_index).to_equal(1)  # oracle: the GetField is the second instruction
expect(calls[1].advice_function).to_equal("on_set")
expect(calls[1].join_point_kind).to_equal(JoinPointKind.FieldSet)
expect(calls[1].instruction_index).to_equal(2)  # oracle: the SetField is the third instruction
expect(rmw.len()).to_equal(2)  # oracle: a read-modify-write matches both field rules
expect(rmw[1].instruction_index).to_equal(2)  # oracle: the set side anchors on the SetField
```

</details>

#### skips disabled weaving, other functions, init sites and functions with no instruction

- Collect with weaving disabled, with no sites, for another function, for an init site, and for an empty block
- Observe nothing is collected except the first-instruction fallback
   - Exec capture: after_step
   - Evidence: execution result verified by 7 expected checks
   - Expected: mir_collect_attr_site_calls_v1(f, "compiler.ast", read, WeavingConfig.disabled()).len() equals `0)  # oracle: weaving is off`
   - Expected: mir_collect_attr_site_calls_v1(f, "compiler.ast", [], field_rules()).len() equals `0)  # oracle: no sites`
   - Expected: mir_collect_attr_site_calls_v1(f, "compiler.ast", [site(HirAttrAccessKindV1.Read, "other")], field_rules()).len() equals `0)  # oracle: the site belongs to another function`
   - Expected: mir_collect_attr_site_calls_v1(f, "compiler.ast", [site(HirAttrAccessKindV1.Init, "run_eval")], field_rules()).len() equals `0)  # oracle: init is not a field join point`
   - Expected: mir_collect_attr_site_calls_v1(bare, "compiler.ast", read, field_rules()).len() equals `0)  # oracle: no instruction to anchor on`
   - Expected: fallback.len() equals `1)  # oracle: only the get rule matches the read`
   - Expected: fallback[0].instruction_index equals `0)  # oracle: no field read, so the first instruction anchors it`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-004
step("Collect with weaving disabled, with no sites, for another function, for an init site, and for an empty block")
val f = mir_fn("run_eval", 1, [block(0, [nop()], MirTerminator.Ret(None))], 0)
val bare = mir_fn("run_eval", 1, [block(0, [], MirTerminator.Ret(None))], 0)
val read = [site(HirAttrAccessKindV1.Read, "run_eval")]
val fallback = mir_collect_attr_site_calls_v1(f, "compiler.ast", read, field_rules())
step("Observe nothing is collected except the first-instruction fallback")
expect(mir_collect_attr_site_calls_v1(f, "compiler.ast", read, WeavingConfig.disabled()).len()).to_equal(0)  # oracle: weaving is off
expect(mir_collect_attr_site_calls_v1(f, "compiler.ast", [], field_rules()).len()).to_equal(0)  # oracle: no sites
expect(mir_collect_attr_site_calls_v1(f, "compiler.ast", [site(HirAttrAccessKindV1.Read, "other")], field_rules()).len()).to_equal(0)  # oracle: the site belongs to another function
expect(mir_collect_attr_site_calls_v1(f, "compiler.ast", [site(HirAttrAccessKindV1.Init, "run_eval")], field_rules()).len()).to_equal(0)  # oracle: init is not a field join point
expect(mir_collect_attr_site_calls_v1(bare, "compiler.ast", read, field_rules()).len()).to_equal(0)  # oracle: no instruction to anchor on
expect(fallback.len()).to_equal(1)  # oracle: only the get rule matches the read
expect(fallback[0].instruction_index).to_equal(0)  # oracle: no field read, so the first instruction anchors it
```

</details>

#### weaves a module's attribute sites, reports refused advice and leaves other functions alone

- Weave a module with one matching function and one function without sites, then one whose rule asks for an error outcome
- Observe the matching function gains its advice, the refused one is reported and left unchanged
   - Exec capture: after_step
   - Evidence: execution result verified by 7 expected checks
   - Expected: woven.1.len() equals `0)  # oracle: every placement was valid`
   - Expected: names(woven.0.functions[SymbolId(id: 1)].blocks[0]) equals `["on_get", "original"]`
   - Expected: names(woven.0.functions[SymbolId(id: 2)].blocks[0]) equals `["original"]`
   - Expected: refused.1.len() equals `1)  # oracle: one refused field placement`
   - Expected: names(refused.0.functions[SymbolId(id: 1)].blocks[0]) equals `["original"]`
   - Expected: off.1.len() equals `0)  # oracle: disabled weaving reports nothing`
   - Expected: names(off.0.functions[SymbolId(id: 1)].blocks[0]) equals `["original"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-004
step("Weave a module with one matching function and one function without sites, then one whose rule asks for an error outcome")
val hot = mir_fn("run_eval", 1, [block(0, [get_field()], MirTerminator.Ret(None))], 0)
val cold = mir_fn("idle", 2, [block(0, [nop()], MirTerminator.Ret(None))], 0)
val m = module_of([hot, cold], [site(HirAttrAccessKindV1.Read, "run_eval")])
val woven = weave_mir_attr_sites_v1(m, field_rules())
val bad_rules = WeavingConfig.from_rules([
    WeavingRule(predicate_text: "get(BinaryExprView.op)", advice_function: "on_fail", form: AdviceForm.AfterError, priority: 1)])
val refused = weave_mir_attr_sites_v1(m, bad_rules)
val off = weave_mir_attr_sites_v1(m, WeavingConfig.disabled())
step("Observe the matching function gains its advice, the refused one is reported and left unchanged")
expect(woven.1.len()).to_equal(0)  # oracle: every placement was valid
expect(names(woven.0.functions[SymbolId(id: 1)].blocks[0])).to_equal(["on_get", "original"])
expect(names(woven.0.functions[SymbolId(id: 2)].blocks[0])).to_equal(["original"])
expect(refused.1.len()).to_equal(1)  # oracle: one refused field placement
expect(names(refused.0.functions[SymbolId(id: 1)].blocks[0])).to_equal(["original"])
expect(off.1.len()).to_equal(0)  # oracle: disabled weaving reports nothing
expect(names(off.0.functions[SymbolId(id: 1)].blocks[0])).to_equal(["original"])
```

</details>

### MIR advice injection: placement order and attribute-site edge cases

#### orders instruction advice by block and coordinate whatever order the requests arrive in

- Weave advice listed against source order, within one block and across two blocks
- Observe each advice sits at its own anchor, and same-anchor advice keeps request order
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: names(woven.blocks[0]) equals `["in_abort", "original"]`
   - Expected: names(woven.blocks[1]) equals `["early_in_entry", "in_entry_after", "original", "late_in_entry", "original"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-003
step("Weave advice listed against source order, within one block and across two blocks")
val f = mir_fn("target", 1, [block(9, [nop()], MirTerminator.Abort("failed")),
    block(4, [nop(), nop()], MirTerminator.Ret(None))], 4)
val result = WeavingResult(join_points_woven: 4, advices_inserted: 4, advice_calls: [
    call(JoinPointKind.FunctionCall, "late_in_entry", AdviceForm.Before, 4, 1),
    call(JoinPointKind.FunctionCall, "early_in_entry", AdviceForm.Before, 4, 0),
    call(JoinPointKind.FunctionCall, "in_abort", AdviceForm.Before, 9, 0),
    call(JoinPointKind.FunctionCall, "in_entry_after", AdviceForm.Before, 4, 0)], diagnostics: [])
val woven = apply_weaving_result_checked_v1(f, result).unwrap()
step("Observe each advice sits at its own anchor, and same-anchor advice keeps request order")
expect(names(woven.blocks[0])).to_equal(["in_abort", "original"])
expect(names(woven.blocks[1])).to_equal(["early_in_entry", "in_entry_after", "original", "late_in_entry", "original"])
```

</details>

#### collects nothing for a function without blocks and leaves a module without sites unchanged

- Collect for a read site of a function with no block, then weave a module that has no attribute sites
- Observe no advice is collected, no diagnostic is raised and the function keeps its only instruction
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: no_block.len() equals `0)  # oracle: there is no instruction to anchor on`
   - Expected: untouched.1.len() equals `0)  # oracle: nothing to weave, nothing to refuse`
   - Expected: names(untouched.0.functions[SymbolId(id: 1)].blocks[0]) equals `["original"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-004
step("Collect for a read site of a function with no block, then weave a module that has no attribute sites")
val empty = mir_fn("run_eval", 1, [], 0)
val hot = mir_fn("run_eval", 1, [block(0, [get_field()], MirTerminator.Ret(None))], 0)
val no_block = mir_collect_attr_site_calls_v1(empty, "compiler.ast",
    [site(HirAttrAccessKindV1.Read, "run_eval")], field_rules())
val untouched = weave_mir_attr_sites_v1(module_of([hot], []), field_rules())
step("Observe no advice is collected, no diagnostic is raised and the function keeps its only instruction")
expect(no_block.len()).to_equal(0)  # oracle: there is no instruction to anchor on
expect(untouched.1.len()).to_equal(0)  # oracle: nothing to weave, nothing to refuse
expect(names(untouched.0.functions[SymbolId(id: 1)].blocks[0])).to_equal(["original"])
```

</details>

#### places an after-advice behind a before-advice of the same anchor whichever was requested first

- Weave an after-advice requested before a before-advice at one anchor, and two after-advices at another
- Observe the before-advice precedes its instruction, the after-advices follow it in request order
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: names(woven_mixed.blocks[0]) equals `["before_one", "original", "after_one", "original"]`
   - Expected: names(woven_after.blocks[0]) equals `["original", "original", "after_one", "after_two"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-AOP-MIRINJ-003
step("Weave an after-advice requested before a before-advice at one anchor, and two after-advices at another")
val f = mir_fn("target", 1, [block(4, [nop(), nop()], MirTerminator.Ret(None))], 4)
val mixed = WeavingResult(join_points_woven: 2, advices_inserted: 2, advice_calls: [
    call(JoinPointKind.FunctionCall, "after_one", AdviceForm.AfterSuccess, 4, 0),
    call(JoinPointKind.FunctionCall, "before_one", AdviceForm.Before, 4, 0)], diagnostics: [])
val both_after = WeavingResult(join_points_woven: 2, advices_inserted: 2, advice_calls: [
    call(JoinPointKind.FunctionCall, "after_one", AdviceForm.AfterSuccess, 4, 1),
    call(JoinPointKind.FunctionCall, "after_two", AdviceForm.AfterSuccess, 4, 1)], diagnostics: [])
val woven_mixed = apply_weaving_result_checked_v1(f, mixed).unwrap()
val woven_after = apply_weaving_result_checked_v1(f, both_after).unwrap()
step("Observe the before-advice precedes its instruction, the after-advices follow it in request order")
expect(names(woven_mixed.blocks[0])).to_equal(["before_one", "original", "after_one", "original"])
expect(names(woven_after.blocks[0])).to_equal(["original", "original", "after_one", "after_two"])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 17 |
| Active scenarios | 17 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-AOP-MIRINJ-001`
- `REQ-AOP-MIRINJ-002`
- `REQ-AOP-MIRINJ-003`
- `REQ-AOP-MIRINJ-004`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `393bf8d1f4a6c40ba1aa9fe815ed010eed84326c3d77840ab0e5e6fe08348d6a`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `393bf8d1f4a6c40ba1aa9fe815ed010eed84326c3d77840ab0e5e6fe08348d6a`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `393bf8d1f4a6c40ba1aa9fe815ed010eed84326c3d77840ab0e5e6fe08348d6a`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **100/100**; effective score: **100/100**; blockers: **0**.

SSpec documentization score: 100/100
source: 01_unit/compiler/mir/aop_injection_spec.spl
mirror: doc/06_spec/01_unit/compiler/mir/aop_injection_spec.md (current)
findings: 0 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
<!-- sspec-maintain:scorecard:end -->
