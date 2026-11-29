# perf_facts_spec

> Purpose: Prove that shared MIR performance facts build one reusable CFG view

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 25 | 25 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_facts_spec

Purpose: Prove that shared MIR performance facts build one reusable CFG view

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir_opt/perf_facts_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: Prove that shared MIR performance facts build one reusable CFG view
and expose exactly the analyses a consumer requests (REQ-013, the shared MIR
fact service). Audience: compiler analysis and optimizer maintainers who own
`src/compiler/60.mir_opt/mir_opt/perf_facts.spl`, the loop detector, the storage
access analysis, the vectorizer recipe, and the DCE skeleton that consumes the
facts.

## Operator workflow
Run `simple test test/01_unit/compiler/mir_opt/perf_facts_spec.spl` from the
repository root. Fixtures are hand-built MIR functions (the _pf_* helpers).
Three scenarios also read pass source files under `src/compiler/60.mir_opt/`
relative to the repository root, so the working directory matters.

## Compatibility and limitations
The source-reading scenarios pin pass wiring by string and are a stopgap for
behavioural checks; they break on a rename and say nothing about performance.
Facts are revision-bound and no memory or timing target is measured here. The
DCE scenarios document that the skeleton pass transforms nothing even when
liveness is complete.

## Verification guidance and troubleshooting
A CFG or dominance failure means the shared index disagrees with the block
graph. A def-use or liveness failure means a fact was invented or lost, or a
completeness flag was not failed closed on unadmitted metadata, dangling edges,
or duplicate identities. A loop failure names the header, latch, body, or exit
that moved. A capability failure means a request or a production analysis
builds more fact families than it asks for.

## Scenarios

### shared MIR PerfFacts

#### indexes successors, predecessors, and storage order in one build

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyze one function with shared performance facts
   - Expected: facts.block_count equals `3)  # oracle: the fixture function has three blocks, 0, 1, and 2`
   - Expected: facts.block_index[0] equals `0)  # oracle: block 0 is stored first, so its storage index is 0`
   - Expected: perf_facts_successors(facts, BlockId(id: 0)).len() equals `2)  # oracle: block 0 ends in an If to blocks 1 and 2`
   - Expected: perf_facts_predecessors(facts, BlockId(id: 2)).len() equals `2)  # oracle: block 2 is reached from block 0 (If) and block 1 (Goto`
   - Expected: perf_facts_dominates(facts, BlockId(id: 0), BlockId(id: 2)) is true
   - Expected: perf_facts_dominates(facts, BlockId(id: 1), BlockId(id: 2)) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Analyze one function with shared performance facts")
val facts = perf_facts_build(_pf_function())
expect(facts.block_count).to_equal(3)  # oracle: the fixture function has three blocks, 0, 1, and 2
expect(facts.block_index[0]).to_equal(0)  # oracle: block 0 is stored first, so its storage index is 0
expect(perf_facts_successors(facts, BlockId(id: 0)).len()).to_equal(2)  # oracle: block 0 ends in an If to blocks 1 and 2
expect(perf_facts_predecessors(facts, BlockId(id: 2)).len()).to_equal(2)  # oracle: block 2 is reached from block 0 (If) and block 1 (Goto)
expect(perf_facts_dominates(facts, BlockId(id: 0), BlockId(id: 2))).to_equal(true)
expect(perf_facts_dominates(facts, BlockId(id: 1), BlockId(id: 2))).to_equal(false)
```

</details>

#### returns empty adjacency for an unknown block without inventing facts

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Reject unavailable CFG facts
   - Expected: perf_facts_successors(facts, BlockId(id: 99)).len() equals `0)  # oracle: block 99 does not exist, so no edge may be invented`
   - Expected: perf_facts_predecessors(facts, BlockId(id: 99)).len() equals `0)  # oracle: block 99 does not exist, so no edge may be invented`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Reject unavailable CFG facts")
val facts = perf_facts_build(_pf_function())
expect(perf_facts_successors(facts, BlockId(id: 99)).len()).to_equal(0)  # oracle: block 99 does not exist, so no edge may be invented
expect(perf_facts_predecessors(facts, BlockId(id: 99)).len()).to_equal(0)  # oracle: block 99 does not exist, so no edge may be invented
```

</details>

#### builds ordered high fan-in predecessor lists without dictionary copyback

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Append CFG edges into owned predecessor buckets


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Append CFG edges into owned predecessor buckets")
val facts = perf_facts_build(_pf_function_with_blocks([
    _pf_block(0, MirTerminator.Goto(BlockId(id: 4))),
    _pf_block(1, MirTerminator.Goto(BlockId(id: 4))),
    _pf_block(2, MirTerminator.If(
        mir_operand_const_bool(true), BlockId(id: 4), BlockId(id: 4))),
    _pf_block(3, MirTerminator.Goto(BlockId(id: 4))),
    _pf_block(4, MirTerminator.Ret(nil))
]))
expect(perf_facts_predecessors(facts, BlockId(id: 4))).to_equal(
    [0, 1, 2, 2, 3])
val source = read_file(
    "src/compiler/60.mir_opt/mir_opt/perf_facts.spl")
expect(source).to_contain("predecessor_buckets[bucket].push(block.id.id)")
assert_false(source.contains("var incoming = predecessors[successor.id] ?? []"))
```

</details>

#### derives dominance from CFG rather than block storage order

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Analyze blocks stored out of control-flow order
   - Expected: facts.reverse_postorder[0].id equals `0)  # oracle: reverse postorder starts at entry block 0 even though storage l... (full value in folded executable source)`
   - Expected: perf_facts_dominates(facts, BlockId(id: 0), BlockId(id: 2)) is true
   - Expected: perf_facts_dominates(facts, BlockId(id: 1), BlockId(id: 2)) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Analyze blocks stored out of control-flow order")
val local0 = LocalId(id: 0)
val local1 = LocalId(id: 1)
val func = _pf_function_with_locals_blocks([
    MirLocal(local0, Some("left"), MirType.i64(), LocalKind.Temp, false),
    MirLocal(local1, Some("sum"), MirType.i64(), LocalKind.Temp, false)
], [
    _pf_block(2, MirTerminator.Ret(nil)),
    _pf_block(0, MirTerminator.If(mir_operand_const_bool(true), BlockId(id: 1), BlockId(id: 2))),
    _pf_block(1, MirTerminator.Goto(BlockId(id: 2)))
])
val facts = perf_facts_build(func)
expect(facts.reverse_postorder[0].id).to_equal(0)  # oracle: reverse postorder starts at entry block 0 even though storage lists block 2 first
expect(perf_facts_dominates(facts, BlockId(id: 0), BlockId(id: 2))).to_equal(true)
expect(perf_facts_dominates(facts, BlockId(id: 1), BlockId(id: 2))).to_equal(false)
```

</details>

<details>
<summary>Advanced: records complete loop exit edges and leaves unproved trip counts unknown</summary>

#### records complete loop exit edges and leaves unproved trip counts unknown

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Reject incomplete induction facts
   - Expected: detector.loops.len() equals `1)  # oracle: the fixture has one back edge, from block 1 to block 0`
   - Expected: detector.loops[0].exit_edges.len() equals `1)  # oracle: the loop leaves once, from its header to block 2`
   - Expected: detector.loops[0].exit_edges[0].from.id equals `0)  # oracle: the exit leaves from the loop header, block 0`
   - Expected: detector.loops[0].exit_edges[0].to.id equals `2)  # oracle: the exit lands on the Ret block 2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Reject incomplete induction facts")
val func = _pf_function_with_blocks([
    _pf_block(0, MirTerminator.If(mir_operand_const_bool(true), BlockId(id: 1), BlockId(id: 2))),
    _pf_block(1, MirTerminator.Goto(BlockId(id: 0))),
    _pf_block(2, MirTerminator.Ret(nil))
])
var detector = LoopDetector.new()
detector.detect_loops(func)
expect(detector.loops.len()).to_equal(1)  # oracle: the fixture has one back edge, from block 1 to block 0
expect(detector.loops[0].exit_edges.len()).to_equal(1)  # oracle: the loop leaves once, from its header to block 2
expect(detector.loops[0].exit_edges[0].from.id).to_equal(0)  # oracle: the exit leaves from the loop header, block 0
expect(detector.loops[0].exit_edges[0].to.id).to_equal(2)  # oracle: the exit lands on the Ret block 2
expect(detector.loops[0].trip_count).to_be_nil()
```

</details>


</details>

#### keeps unknown trip counts free of a dormant comparison recognizer

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Prevent mechanical activation of unproved trip-count inference


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Prevent mechanical activation of unproved trip-count inference")
val source = read_file("src/compiler/60.mir_opt/mir_opt/loop_detect.spl")
assert_false(source.contains("Unreachable reference recognizer"))
assert_false(source.contains("extract_comparison_bound"))
assert_false(source.contains("operand_const_int"))
```

</details>

<details>
<summary>Advanced: keeps an inner natural loop from absorbing its outer cycle</summary>

#### keeps an inner natural loop from absorbing its outer cycle

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Build dominance-scoped nested natural loops
   - Expected: detector.loops.len() equals `2)  # oracle: an inner loop headed at block 2 and an outer loop headed at blo... (full value in folded executable source)`
   - Expected: inner_body equals `[3]`
   - Expected: inner_exits equals `[4]`
   - Expected: outer_body equals `[2, 3, 4]`
   - Expected: outer_exits equals `[5]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Build dominance-scoped nested natural loops")
val func = _pf_function_with_blocks([
    _pf_block(0, MirTerminator.Goto(BlockId(id: 1))),
    _pf_block(1, MirTerminator.If(mir_operand_const_bool(true), BlockId(id: 2), BlockId(id: 5))),
    _pf_block(2, MirTerminator.If(mir_operand_const_bool(true), BlockId(id: 3), BlockId(id: 4))),
    _pf_block(3, MirTerminator.Goto(BlockId(id: 2))),
    _pf_block(4, MirTerminator.Goto(BlockId(id: 1))),
    _pf_block(5, MirTerminator.Ret(nil))
])
var detector = LoopDetector.new()
detector.detect_loops(func)
expect(detector.loops.len()).to_equal(2)  # oracle: an inner loop headed at block 2 and an outer loop headed at block 1

var inner_body: [i64] = []
var inner_exits: [i64] = []
var outer_body: [i64] = []
var outer_exits: [i64] = []
for loop_info in detector.loops:
    if loop_info.header.id == 2:
        for block in loop_info.body: inner_body.push(block.id)
        for edge in loop_info.exit_edges: inner_exits.push(edge.to.id)
    elif loop_info.header.id == 1:
        for block in loop_info.body: outer_body.push(block.id)
        for edge in loop_info.exit_edges: outer_exits.push(edge.to.id)

expect(inner_body).to_equal([3])
expect(inner_exits).to_equal([4])
expect(outer_body).to_equal([2, 3, 4])
expect(outer_exits).to_equal([5])
```

</details>


</details>

#### unions multiple dominance-proven latches once

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Build one natural loop from multiple backedges
   - Expected: detector.loops.len() equals `1)  # oracle: several latches that share a header form one natural loop`
   - Expected: detector.loops[0].header.id equals `1)  # oracle: block 1 is the header every latch jumps back to`
   - Expected: detector.loops[0].backedges.len() equals `2)  # oracle: blocks 2 and 3 both jump back to the header`
   - Expected: detector.loops[0].backedges[0].id equals `2)  # oracle: the first latch in block order is block 2`
   - Expected: detector.loops[0].backedges[1].id equals `3)  # oracle: the second latch is block 3`
   - Expected: body equals `[2, 3]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Build one natural loop from multiple backedges")
val func = _pf_function_with_blocks([
    _pf_block(0, MirTerminator.Goto(BlockId(id: 1))),
    _pf_block(1, MirTerminator.If(mir_operand_const_bool(true), BlockId(id: 2), BlockId(id: 3))),
    _pf_block(2, MirTerminator.If(
        mir_operand_const_bool(true), BlockId(id: 1), BlockId(id: 1))),
    _pf_block(3, MirTerminator.Goto(BlockId(id: 1)))
])
var detector = LoopDetector.new()
detector.detect_loops(func)
expect(detector.loops.len()).to_equal(1)  # oracle: several latches that share a header form one natural loop
expect(detector.loops[0].header.id).to_equal(1)  # oracle: block 1 is the header every latch jumps back to
expect(detector.loops[0].backedges.len()).to_equal(2)  # oracle: blocks 2 and 3 both jump back to the header
expect(detector.loops[0].backedges[0].id).to_equal(2)  # oracle: the first latch in block order is block 2
expect(detector.loops[0].backedges[1].id).to_equal(3)  # oracle: the second latch is block 3
var body: [i64] = []
for block in detector.loops[0].body: body.push(block.id)
expect(body).to_equal([2, 3])
val source = read_file(
    "src/compiler/60.mir_opt/mir_opt/loop_detect.spl")
expect(source).to_contain(
    "header_latch_buckets[bucket].push(block.id)")
assert_false(source.contains(
    "var latches = header_latches[succ.id]"))
```

</details>

#### builds linear definition and use sites including terminators

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Reuse one function-local def-use index
   - Expected: facts.def_use_complete is true
   - Expected: perf_facts_definitions(facts, local0).len() equals `1)  # oracle: local0 is defined once, by the Const instruction`
   - Expected: perf_facts_definitions(facts, local1).len() equals `1)  # oracle: local1 is defined once, by the BinOp instruction`
   - Expected: perf_facts_uses(facts, local0).len() equals `2)  # oracle: the BinOp reads local0 as both of its operands`
   - Expected: perf_facts_uses(facts, local1).len() equals `1)  # oracle: only the Ret terminator reads local1`
   - Expected: perf_facts_uses(facts, local1)[0].is_terminator is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Reuse one function-local def-use index")
val local0 = LocalId(id: 0)
val local1 = LocalId(id: 1)
val func = _pf_function_with_locals_blocks([
    MirLocal(local0, Some("left"), MirType.i64(), LocalKind.Temp, false),
    MirLocal(local1, Some("sum"), MirType.i64(), LocalKind.Temp, false)
], [
    _pf_block_with(0, [
        MirInst(MirInstKind.Const(local0, MirConstValue.Int(4), MirType.i64()), nil),
        MirInst(MirInstKind.BinOp(local1, MirBinOp.Add,
            mir_operand_copy(local0), mir_operand_copy(local0)), nil)
    ], MirTerminator.Ret(Some(mir_operand_copy(local1))))
])
val facts = perf_facts_build(func)
expect(facts.def_use_complete).to_equal(true)
expect(perf_facts_definitions(facts, local0).len()).to_equal(1)  # oracle: local0 is defined once, by the Const instruction
expect(perf_facts_definitions(facts, local1).len()).to_equal(1)  # oracle: local1 is defined once, by the BinOp instruction
expect(perf_facts_uses(facts, local0).len()).to_equal(2)  # oracle: the BinOp reads local0 as both of its operands
expect(perf_facts_uses(facts, local1).len()).to_equal(1)  # oracle: only the Ret terminator reads local1
expect(perf_facts_uses(facts, local1)[0].is_terminator).to_equal(true)
```

</details>

#### propagates block liveness through a branch without rescanning MIR

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Reuse shared block liveness
   - Expected: facts.liveness_complete is true
   - Expected: facts.liveness_budget_exhausted is false
   - Expected: perf_facts_is_live_out(facts, BlockId(id: 0), local0) is true
   - Expected: perf_facts_is_live_in(facts, BlockId(id: 1), local0) is true
   - Expected: perf_facts_is_live_in(facts, BlockId(id: 2), local0) is false
   - Expected: perf_facts_is_live_in(facts, BlockId(id: 0), local0) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Reuse shared block liveness")
val local0 = LocalId(id: 0)
val local1 = LocalId(id: 1)
val func = _pf_function_with_locals_blocks([
    MirLocal(local0, Some("value"), MirType.i64(), LocalKind.Temp, false),
    MirLocal(local1, Some("copy"), MirType.i64(), LocalKind.Temp, false)
], [
    _pf_block_with(0, [
        MirInst(MirInstKind.Const(local0, MirConstValue.Int(4), MirType.i64()), nil)
    ], MirTerminator.If(mir_operand_const_bool(true), BlockId(id: 1), BlockId(id: 2))),
    _pf_block_with(1, [
        MirInst(MirInstKind.Copy(local1, local0), nil)
    ], MirTerminator.Goto(BlockId(id: 3))),
    _pf_block(2, MirTerminator.Goto(BlockId(id: 3))),
    _pf_block(3, MirTerminator.Ret(nil))
])
val facts = perf_facts_build(func)
expect(facts.liveness_complete).to_equal(true)
expect(facts.liveness_budget_exhausted).to_equal(false)
expect(perf_facts_is_live_out(facts, BlockId(id: 0), local0)).to_equal(true)
expect(perf_facts_is_live_in(facts, BlockId(id: 1), local0)).to_equal(true)
expect(perf_facts_is_live_in(facts, BlockId(id: 2), local0)).to_equal(false)
expect(perf_facts_is_live_in(facts, BlockId(id: 0), local0)).to_equal(false)
```

</details>

#### marks use before definition live at block entry

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Preserve use-before-definition semantics
   - Expected: facts.liveness_complete is true
   - Expected: perf_facts_is_live_in(facts, BlockId(id: 0), local0) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Preserve use-before-definition semantics")
val local0 = LocalId(id: 0)
val local1 = LocalId(id: 1)
val func = _pf_function_with_locals_blocks([
    MirLocal(local0, Some("input"), MirType.i64(), LocalKind.Var, false),
    MirLocal(local1, Some("copy"), MirType.i64(), LocalKind.Temp, false)
], [
    _pf_block_with(0, [
        MirInst(MirInstKind.Copy(local1, local0), nil),
        MirInst(MirInstKind.Const(local0, MirConstValue.Int(9), MirType.i64()), nil)
    ], MirTerminator.Ret(nil))
])
val facts = perf_facts_build(func)
expect(facts.liveness_complete).to_equal(true)
expect(perf_facts_is_live_in(facts, BlockId(id: 0), local0)).to_equal(true)
```

</details>

#### covers ownership SIMD and nested-place local accesses

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Model representative MIR access families
   - Expected: freeze_access.covered is true
   - Expected: freeze_access.uses equals `[base]`
   - Expected: simd_access.defs equals `[vector]`
   - Expected: simd_access.uses equals `[base, right]`
   - Expected: ref_access.covered is true
   - Expected: ref_access.defs equals `[reference]`
   - Expected: ref_access.uses equals `[base, index]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Model representative MIR access families")
val base = LocalId(id: 0)
val index = LocalId(id: 1)
val right = LocalId(id: 2)
val vector = LocalId(id: 3)
val reference = LocalId(id: 4)
val freeze_access = perf_instruction_access(
    MirInst(MirInstKind.FreezeRegion(base), nil))
expect(freeze_access.covered).to_equal(true)
expect(freeze_access.uses).to_equal([base])
val simd_access = perf_instruction_access(MirInst(
    MirInstKind.SimdAddF32x4(vector, mir_operand_copy(base), mir_operand_copy(right)), nil))
expect(simd_access.defs).to_equal([vector])
expect(simd_access.uses).to_equal([base, right])
val ref_access = perf_instruction_access(MirInst(MirInstKind.Ref(
    reference, MirBorrowKind.Shared,
    MirPlace(base, [MirProjection.Deref, MirProjection.Index(index)])), nil))
expect(ref_access.covered).to_equal(true)
expect(ref_access.defs).to_equal([reference])
expect(ref_access.uses).to_equal([base, index])
```

</details>

#### fails def-use completeness closed for semantically unadmitted metadata

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Reject incomplete def-use coverage
   - Expected: facts.def_use_complete is false
   - Expected: facts.uncovered_instruction_count equals `1)  # oracle: the ResultMatchSemantic instruction is the one unadmitted instr... (full value in folded executable source)`
   - Expected: facts.liveness_complete is false
   - Expected: facts.block_definition_bits.len() equals `0)  # oracle: liveness is not computed after a failed completeness check, so ... (full value in folded executable source)`
   - Expected: facts.block_use_before_definition_bits.len() equals `0)  # oracle: liveness is not computed after a failed completeness check, so ... (full value in folded executable source)`
   - Expected: facts.live_in_bits.len() equals `0)  # oracle: liveness is not computed after a failed completeness check, so ... (full value in folded executable source)`
   - Expected: facts.live_out_bits.len() equals `0)  # oracle: liveness is not computed after a failed completeness check, so ... (full value in folded executable source)`
   - Expected: perf_facts_is_live_in(facts, BlockId(id: 0), LocalId(id: 0)) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Reject incomplete def-use coverage")
val func = _pf_function_with_locals_blocks([
    MirLocal(LocalId(id: 0), Some("scrutinee"), MirType.i64(), LocalKind.Temp, false),
    MirLocal(LocalId(id: 1), Some("destination"), MirType.i64(), LocalKind.Temp, false),
    MirLocal(LocalId(id: 2), Some("ok_payload"), MirType.i64(), LocalKind.Temp, false),
    MirLocal(LocalId(id: 3), Some("err_payload"), MirType.i64(), LocalKind.Temp, false)
], [
    _pf_block_with(0, [
        MirInst(MirInstKind.ResultMatchSemantic(
            LocalId(id: 0), LocalId(id: 1), BlockId(id: 1), BlockId(id: 2),
            BlockId(id: 3), LocalId(id: 2), LocalId(id: 3)), nil)
    ], MirTerminator.Ret(nil))
])
val facts = perf_facts_build(func)
expect(facts.def_use_complete).to_equal(false)
expect(facts.uncovered_instruction_count).to_equal(1)  # oracle: the ResultMatchSemantic instruction is the one unadmitted instruction
expect(facts.liveness_complete).to_equal(false)
expect(facts.block_definition_bits.len()).to_equal(0)  # oracle: liveness is not computed after a failed completeness check, so the dense bit matrices stay empty
expect(facts.block_use_before_definition_bits.len()).to_equal(0)  # oracle: liveness is not computed after a failed completeness check, so the dense bit matrices stay empty
expect(facts.live_in_bits.len()).to_equal(0)  # oracle: liveness is not computed after a failed completeness check, so the dense bit matrices stay empty
expect(facts.live_out_bits.len()).to_equal(0)  # oracle: liveness is not computed after a failed completeness check, so the dense bit matrices stay empty
expect(perf_facts_is_live_in(facts, BlockId(id: 0), LocalId(id: 0))).to_equal(false)
expect(perf_instruction_access(MirInst(MirInstKind.GpuLaunch([]), nil)).covered).to_be(false)
expect(perf_instruction_access(MirInst(MirInstKind.VhdlProcess(
    VhdlProcessKind.Combinational([]), BlockId(id: 1)), nil)).covered).to_be(false)
```

</details>

#### fails liveness closed for a dangling CFG edge

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Reject incomplete CFG liveness
   - Expected: facts.cfg_complete is false
   - Expected: facts.invalid_block_reference_count equals `1)  # oracle: the Goto to block 99 is the one dangling reference`
   - Expected: facts.liveness_complete is false
   - Expected: facts.block_definition_bits.len() equals `0)  # oracle: liveness is not computed on a broken CFG, so the dense bit matr... (full value in folded executable source)`
   - Expected: facts.block_use_before_definition_bits.len() equals `0)  # oracle: liveness is not computed on a broken CFG, so the dense bit matr... (full value in folded executable source)`
   - Expected: facts.live_in_bits.len() equals `0)  # oracle: liveness is not computed on a broken CFG, so the dense bit matr... (full value in folded executable source)`
   - Expected: facts.live_out_bits.len() equals `0)  # oracle: liveness is not computed on a broken CFG, so the dense bit matr... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Reject incomplete CFG liveness")
val facts = perf_facts_build(_pf_function_with_blocks([
    _pf_block(0, MirTerminator.Goto(BlockId(id: 99)))
]))
expect(facts.cfg_complete).to_equal(false)
expect(facts.invalid_block_reference_count).to_equal(1)  # oracle: the Goto to block 99 is the one dangling reference
expect(facts.liveness_complete).to_equal(false)
expect(facts.block_definition_bits.len()).to_equal(0)  # oracle: liveness is not computed on a broken CFG, so the dense bit matrices stay empty
expect(facts.block_use_before_definition_bits.len()).to_equal(0)  # oracle: liveness is not computed on a broken CFG, so the dense bit matrices stay empty
expect(facts.live_in_bits.len()).to_equal(0)  # oracle: liveness is not computed on a broken CFG, so the dense bit matrices stay empty
expect(facts.live_out_bits.len()).to_equal(0)  # oracle: liveness is not computed on a broken CFG, so the dense bit matrices stay empty
```

</details>

#### keeps DCE Skeleton unchanged even when shared liveness is complete

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Keep analysis facts separate from transformation authority
   - Expected: optimized.blocks[0].instructions.len() equals `2)  # oracle: the skeleton pass keeps both Const instructions`
   - Expected: dce.removed_instructions equals `0)  # oracle: the skeleton pass never removes an instruction, not even the de... (full value in folded executable source)`
   - Expected: dce.iterations equals `0)  # oracle: the skeleton pass runs no fixpoint iteration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Keep analysis facts separate from transformation authority")
val dead = LocalId(id: 0)
val returned = LocalId(id: 1)
val func = _pf_function_with_locals_blocks([
    MirLocal(dead, Some("dead"), MirType.i64(), LocalKind.Temp, false),
    MirLocal(returned, Some("returned"), MirType.i64(), LocalKind.Temp, false)
], [
    _pf_block_with(0, [
        MirInst(MirInstKind.Const(dead, MirConstValue.Int(1), MirType.i64()), nil),
        MirInst(MirInstKind.Const(returned, MirConstValue.Int(2), MirType.i64()), nil)
    ], MirTerminator.Ret(Some(mir_operand_copy(returned))))
])
var dce = create_dce_pass()
val optimized = dce.run_on_function(func)
expect(optimized.blocks[0].instructions.len()).to_equal(2)  # oracle: the skeleton pass keeps both Const instructions
expect(dce.removed_instructions).to_equal(0)  # oracle: the skeleton pass never removes an instruction, not even the dead Const
expect(dce.iterations).to_equal(0)  # oracle: the skeleton pass runs no fixpoint iteration
```

</details>

#### keeps DCE Skeleton unchanged when shared liveness is incomplete

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Fail DCE closed on uncovered MIR
   - Expected: optimized.blocks[0].instructions.len() equals `1)  # oracle: the single ResultMatchSemantic instruction is kept`
   - Expected: dce.removed_instructions equals `0)  # oracle: the skeleton pass removes nothing on uncovered MIR`
   - Expected: dce.iterations equals `0)  # oracle: the skeleton pass runs no fixpoint iteration`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Fail DCE closed on uncovered MIR")
val local0 = LocalId(id: 0)
val local1 = LocalId(id: 1)
val local2 = LocalId(id: 2)
val local3 = LocalId(id: 3)
val func = _pf_function_with_locals_blocks([
    MirLocal(local0, Some("scrutinee"), MirType.i64(), LocalKind.Temp, false),
    MirLocal(local1, Some("destination"), MirType.i64(), LocalKind.Temp, false),
    MirLocal(local2, Some("ok_payload"), MirType.i64(), LocalKind.Temp, false),
    MirLocal(local3, Some("err_payload"), MirType.i64(), LocalKind.Temp, false)
], [
    _pf_block_with(0, [
        MirInst(MirInstKind.ResultMatchSemantic(
            local0, local1, BlockId(id: 1), BlockId(id: 2),
            BlockId(id: 3), local2, local3), nil)
    ], MirTerminator.Ret(nil))
])
var dce = create_dce_pass()
val optimized = dce.run_on_function(func)
expect(optimized.blocks[0].instructions.len()).to_equal(1)  # oracle: the single ResultMatchSemantic instruction is kept
expect(dce.removed_instructions).to_equal(0)  # oracle: the skeleton pass removes nothing on uncovered MIR
expect(dce.iterations).to_equal(0)  # oracle: the skeleton pass runs no fixpoint iteration
```

</details>

#### makes fact invalidation explicit and internally consistent

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Invalidate stale performance facts
   - Expected: perf_fact_preservation_integrity_errors(cfg_only).len() equals `0)  # oracle: a CFG-only preservation set is internally consistent`
   - Expected: perf_facts_invalidated(cfg_only) equals `[`
   - Expected: perf_facts_invalidated(perf_fact_preservation_all()).len() equals `0)  # oracle: preserving every fact family invalidates nothing`
   - Expected: perf_fact_preservation_integrity_errors(invalid).len() equals `2)  # oracle: keeping dominators without CFG and liveness without CFG and def... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Invalidate stale performance facts")
val cfg_only = perf_fact_preservation_cfg_only()
expect(perf_fact_preservation_integrity_errors(cfg_only).len()).to_equal(0)  # oracle: a CFG-only preservation set is internally consistent
expect(perf_facts_invalidated(cfg_only)).to_equal([
    PerfFactKind.DefUse, PerfFactKind.Liveness])
expect(perf_facts_invalidated(perf_fact_preservation_all()).len()).to_equal(0)  # oracle: preserving every fact family invalidates nothing
val invalid = PerfFactPreservation(false, true, false, true)
expect(perf_fact_preservation_integrity_errors(invalid).len()).to_equal(2)  # oracle: keeping dominators without CFG and liveness without CFG and def-use are the two inconsistencies
```

</details>

#### omits dense liveness matrices when consumers do not request them

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Bound analysis memory independently of blocks times locals
   - Expected: facts.cfg_complete is true
   - Expected: facts.def_use_complete is true
   - Expected: facts.live_in_bits.len() equals `0)  # oracle: no liveness was requested, so the dense bit matrices stay empty`
   - Expected: facts.live_out_bits.len() equals `0)  # oracle: no liveness was requested, so the dense bit matrices stay empty`
   - Expected: facts.block_definition_bits.len() equals `0)  # oracle: no liveness was requested, so the dense bit matrices stay empty`
   - Expected: facts.block_use_before_definition_bits.len() equals `0)  # oracle: no liveness was requested, so the dense bit matrices stay empty`
   - Expected: facts.liveness_complete is false
   - Expected: facts.liveness_worklist_visits equals `0)  # oracle: no liveness solve ran, so the worklist was never visited`
   - Expected: facts.liveness_budget_exhausted is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Bound analysis memory independently of blocks times locals")
val local0 = LocalId(id: 0)
val facts = perf_facts_build_without_liveness(
    _pf_function_with_locals_blocks([
        MirLocal(local0, Some("value"), MirType.i64(), LocalKind.Temp, false)
    ], [
        _pf_block_with(0, [
            MirInst(MirInstKind.Const(local0, MirConstValue.Int(1), MirType.i64()), nil)
        ], MirTerminator.Ret(Some(mir_operand_copy(local0))))
    ]))
expect(facts.cfg_complete).to_equal(true)
expect(facts.def_use_complete).to_equal(true)
expect(facts.live_in_bits.len()).to_equal(0)  # oracle: no liveness was requested, so the dense bit matrices stay empty
expect(facts.live_out_bits.len()).to_equal(0)  # oracle: no liveness was requested, so the dense bit matrices stay empty
expect(facts.block_definition_bits.len()).to_equal(0)  # oracle: no liveness was requested, so the dense bit matrices stay empty
expect(facts.block_use_before_definition_bits.len()).to_equal(0)  # oracle: no liveness was requested, so the dense bit matrices stay empty
expect(facts.liveness_complete).to_equal(false)
expect(facts.liveness_worklist_visits).to_equal(0)  # oracle: no liveness solve ran, so the worklist was never visited
expect(facts.liveness_budget_exhausted).to_equal(false)
```

</details>

#### keeps the verifier builder as a no-liveness compatibility alias

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Preserve the existing verifier API without restoring dense facts
   - Expected: facts.cfg_complete is true
   - Expected: facts.live_in_bits.len() equals `0)  # oracle: the verifier builder requests no liveness, so the bit matrices ... (full value in folded executable source)`
   - Expected: facts.live_out_bits.len() equals `0)  # oracle: the verifier builder requests no liveness, so the bit matrices ... (full value in folded executable source)`
   - Expected: facts.liveness_worklist_visits equals `0)  # oracle: the verifier builder requests no liveness, so the worklist was ... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Preserve the existing verifier API without restoring dense facts")
val facts = perf_facts_build_for_verification(_pf_function())
expect(facts.cfg_complete).to_equal(true)
expect(facts.live_in_bits.len()).to_equal(0)  # oracle: the verifier builder requests no liveness, so the bit matrices stay empty
expect(facts.live_out_bits.len()).to_equal(0)  # oracle: the verifier builder requests no liveness, so the bit matrices stay empty
expect(facts.liveness_worklist_visits).to_equal(0)  # oracle: the verifier builder requests no liveness, so the worklist was never visited
```

</details>

#### closes fact dependencies and reports implicit capability expansion

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Make requested compiler analysis costs explicit
   - Expected: perf_fact_request_dependency_errors(raw_dominators) equals `[`
   - Expected: dominators.cfg is true
   - Expected: dominators.def_use is false
   - Expected: perf_fact_request_dependency_errors(raw_liveness) equals `[`
   - Expected: liveness.cfg is true
   - Expected: liveness.def_use is true
   - Expected: liveness.dominators is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Make requested compiler analysis costs explicit")
val raw_dominators = PerfFactRequest(false, true, false, false)
val dominators = perf_fact_request_with_dependencies(raw_dominators)
expect(perf_fact_request_dependency_errors(raw_dominators)).to_equal([
    "dominators require CFG"])
expect(dominators.cfg).to_equal(true)
expect(dominators.def_use).to_equal(false)
val raw_liveness = PerfFactRequest(false, false, false, true)
val liveness = perf_fact_request_with_dependencies(raw_liveness)
expect(perf_fact_request_dependency_errors(raw_liveness)).to_equal([
    "liveness requires CFG", "liveness requires def-use"])
expect(liveness.cfg).to_equal(true)
expect(liveness.def_use).to_equal(true)
expect(liveness.dominators).to_equal(false)
```

</details>

#### builds CFG and dominators without classifying MIR instructions

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Remove def-use CPU and allocation from loop detection
   - Expected: facts.cfg_complete is true
   - Expected: facts.reverse_postorder.len() equals `1)  # oracle: the single block is the only reverse postorder entry`
   - Expected: facts.dominators_complete is true
   - Expected: facts.def_use_complete is false
   - Expected: facts.locals.len() equals `0)  # oracle: def-use was not requested, so no locals are indexed`
   - Expected: facts.uncovered_instruction_count equals `0)  # oracle: instructions are not classified without a def-use request`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Remove def-use CPU and allocation from loop detection")
val func = _pf_function_with_locals_blocks([], [
    _pf_block_with(0, [MirInst(MirInstKind.GpuLaunch([]), nil)],
        MirTerminator.Ret(nil))
])
val facts = perf_facts_build_requested(
    func, perf_fact_request_cfg_dominators())
expect(facts.cfg_complete).to_equal(true)
expect(facts.reverse_postorder.len()).to_equal(1)  # oracle: the single block is the only reverse postorder entry
expect(facts.dominators_complete).to_equal(true)
expect(facts.def_use_complete).to_equal(false)
expect(facts.locals.len()).to_equal(0)  # oracle: def-use was not requested, so no locals are indexed
expect(facts.uncovered_instruction_count).to_equal(0)  # oracle: instructions are not classified without a def-use request
```

</details>

#### builds def-use without CFG or dominator storage

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Remove graph CPU and allocation from storage analyses
   - Expected: facts.def_use_complete is true
   - Expected: perf_facts_definitions(facts, local0).len() equals `1)  # oracle: the Const instruction defines local0 once`
   - Expected: facts.cfg_complete is false
   - Expected: facts.successors.len() equals `0)  # oracle: CFG was not requested, so no successor lists are built`
   - Expected: facts.reverse_postorder.len() equals `0)  # oracle: CFG was not requested, so no reverse postorder is built`
   - Expected: facts.immediate_dominator.len() equals `0)  # oracle: CFG was not requested, so no immediate dominators are built`
   - Expected: facts.dominators_complete is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Remove graph CPU and allocation from storage analyses")
val local0 = LocalId(id: 0)
val func = _pf_function_with_locals_blocks([
    MirLocal(local0, Some("value"), MirType.i64(), LocalKind.Temp, false)
], [
    _pf_block_with(0, [
        MirInst(MirInstKind.Const(
            local0, MirConstValue.Int(1), MirType.i64()), nil)
    ], MirTerminator.Goto(BlockId(id: 99)))
])
val facts = perf_facts_build_requested(func, perf_fact_request_def_use())
expect(facts.def_use_complete).to_equal(true)
expect(perf_facts_definitions(facts, local0).len()).to_equal(1)  # oracle: the Const instruction defines local0 once
expect(facts.cfg_complete).to_equal(false)
expect(facts.successors.len()).to_equal(0)  # oracle: CFG was not requested, so no successor lists are built
expect(facts.reverse_postorder.len()).to_equal(0)  # oracle: CFG was not requested, so no reverse postorder is built
expect(facts.immediate_dominator.len()).to_equal(0)  # oracle: CFG was not requested, so no immediate dominators are built
expect(facts.dominators_complete).to_equal(false)
```

</details>

#### rejects malformed block identity in CFG plus def-use consumers

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Fail vector and storage transforms closed on ambiguous block sites
   - Expected: facts.cfg_complete is false
   - Expected: facts.duplicate_block_identity_count equals `1)  # oracle: block id 0 appears twice in the fixture`
   - Expected: facts.dominators_complete is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Fail vector and storage transforms closed on ambiguous block sites")
val facts = perf_facts_build_requested(
    _pf_function_with_blocks([
        _pf_block(0, MirTerminator.Ret(nil)),
        _pf_block(0, MirTerminator.Ret(nil))
    ]), perf_fact_request_cfg_def_use())
expect(facts.cfg_complete).to_equal(false)
expect(facts.duplicate_block_identity_count).to_equal(1)  # oracle: block id 0 appears twice in the fixture
expect(facts.dominators_complete).to_equal(false)
```

</details>

#### does not allocate dense liveness for duplicate local identities

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Reject known-incomplete inputs before allocating liveness matrices
   - Expected: facts.def_use_complete is false
   - Expected: facts.invalid_local_reference_count equals `1)  # oracle: the duplicated local id 0 is the one invalid local reference`
   - Expected: facts.liveness_complete is false
   - Expected: facts.block_definition_bits.len() equals `0)  # oracle: liveness is not allocated for a function with duplicate local i... (full value in folded executable source)`
   - Expected: facts.block_use_before_definition_bits.len() equals `0)  # oracle: liveness is not allocated for a function with duplicate local i... (full value in folded executable source)`
   - Expected: facts.live_in_bits.len() equals `0)  # oracle: liveness is not allocated for a function with duplicate local i... (full value in folded executable source)`
   - Expected: facts.live_out_bits.len() equals `0)  # oracle: liveness is not allocated for a function with duplicate local i... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Reject known-incomplete inputs before allocating liveness matrices")
val duplicate = LocalId(id: 0)
val facts = perf_facts_build(_pf_function_with_locals_blocks([
    MirLocal(duplicate, Some("first"), MirType.i64(), LocalKind.Temp, false),
    MirLocal(duplicate, Some("second"), MirType.i64(), LocalKind.Temp, false)
], [
    _pf_block(0, MirTerminator.Ret(nil))
]))
expect(facts.def_use_complete).to_equal(false)
expect(facts.invalid_local_reference_count).to_equal(1)  # oracle: the duplicated local id 0 is the one invalid local reference
expect(facts.liveness_complete).to_equal(false)
expect(facts.block_definition_bits.len()).to_equal(0)  # oracle: liveness is not allocated for a function with duplicate local identities
expect(facts.block_use_before_definition_bits.len()).to_equal(0)  # oracle: liveness is not allocated for a function with duplicate local identities
expect(facts.live_in_bits.len()).to_equal(0)  # oracle: liveness is not allocated for a function with duplicate local identities
expect(facts.live_out_bits.len()).to_equal(0)  # oracle: liveness is not allocated for a function with duplicate local identities
```

</details>

#### uses exact capability presets in production analyses

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Prevent unrelated fact families from returning to active paths


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-013
step("Prevent unrelated fact families from returning to active paths")
val loop_source = read_file(
    "src/compiler/60.mir_opt/mir_opt/loop_detect.spl")
expect(loop_source).to_contain("perf_fact_request_cfg_dominators()")
assert_false(loop_source.contains("perf_facts_build_without_liveness"))
val storage_source = read_file(
    "src/compiler/60.mir_opt/mir_opt/storage_access_analysis.spl")
expect(storage_source).to_contain("perf_fact_request_def_use()")
val cfg_def_use_files = [
    "src/compiler/60.mir_opt/mir_opt/_AutoVectorize/recipe.spl",
    "src/compiler/60.mir_opt/mir_opt/typed_storage_view_producer.spl"
]
for file in cfg_def_use_files:
    val source = read_file(file)
    expect(source).to_contain("perf_fact_request_cfg_def_use()")
    expect(source).to_contain("cfg_complete")
    assert_false(source.contains("perf_facts_build_without_liveness"))
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 25 |
| Active scenarios | 25 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-013`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `f6b7510b5ee68876d92eb403b3774fd4b7c5944297db9cc4a20436fdfe33a9c5`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `f6b7510b5ee68876d92eb403b3774fd4b7c5944297db9cc4a20436fdfe33a9c5`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `f6b7510b5ee68876d92eb403b3774fd4b7c5944297db9cc4a20436fdfe33a9c5`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **95/100**; effective score: **95/100**; blockers: **0**.

SSpec documentization score: 95/100
source: 01_unit/compiler/mir_opt/perf_facts_spec.spl
mirror: doc/06_spec/01_unit/compiler/mir_opt/perf_facts_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=85 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/mir_opt/perf_facts_spec.md:1:1: warning SSDOC-EVD-003 [evidence] (-15): source captures are not rendered as manual evidence
  why: Retained evidence must be visible or linked from the professional manual.
  improve: Select a supported evidence display and regenerate.
doc/06_spec/01_unit/compiler/mir_opt/perf_facts_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
