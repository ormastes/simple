# perf_hir_lint_verifier_unit_spec

> Executable spec of the typed-HIR verifier behind the perf lint rule

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 27 | 27 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# perf_hir_lint_verifier_unit_spec

Executable spec of the typed-HIR verifier behind the perf lint rule

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/lint/perf_hir_lint_verifier_unit_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the typed-HIR verifier behind the perf lint rule
(`perf_hir_lint_verifier_v1.spl`), for maintainers of the lint rule and of the
loop-refactoring safety checks. The text scan in `perf_analysis_rule.spl` finds
a candidate `var out: [T] = []` / `for x in xs:` / `out.push(...)` site by
spelling. This verifier decides, from the lowered HIR of the same function,
whether that candidate really is a fresh array builder filled once from a
linear sequence, and which purity facts hold for the pushed value. The rule
turns every fact it cannot prove into a blocked safety obligation, so a
`VerifiedSafe` rewrite only comes from a site this verifier accepted. The same
module answers whether a receiver name is bound to an array or slice, which
keeps `PERF-COST-001` off lookalike receivers.
## Operator workflow
Run: <seed> run test/01_unit/compiler/lint/perf_hir_lint_verifier_unit_spec.spl
Each scenario feeds real Simple source text through `parse_and_build_module`
and `HirLowering`, builds the per-function context with
`build_hir_fn_perf_context_v1`, and asks `verify_hir_builder_in_block_v1` about
one builder, loop variable, iteration source and `for` line, exactly as the lint rule does.
The `vf_*_src` helpers hold that source. Shapes the lint-time lowering never
produces (a plain `If`, a `Loop`, a labelled `for`, a block statement, control
transfer inside a push argument, a filled capture list) are built by hand with
the symbol ids of a lowered function and passed to the same public functions.
## Compatibility and limitations
The verifier reads only the statement right after the builder declaration and
only the outer function block plus nested block statements; it does not look
inside `if` arms or loop bodies for the declaration. The lint-time lowering
gives `if` as `IfChain`, which the context walk and the post-loop scan do not
enter, and it leaves lambda capture lists empty, so a builder captured by a
lambda or changed inside an `if` arm after the loop is not reported as a later
mutation. An index store `out[0] = v` and an assignment `other = out` after the
loop are not reported either. `return`, `break`, `continue`, `throw`, `await`
and `yield` inside a pushed value are reachable only through hand-built HIR
here. The methods `len`, `is_empty` and `iter` count as reads of the builder;
every other method on it counts as a mutation or escape.
## Verification guidance and troubleshooting
A builder reported as not fresh means its declared type is not an array or its
initializer is not an empty array literal. A source reported as not linear
means the iterator is not a plain variable whose resolved type is an array or a
slice (through `&` or `isolated`), or its name differs from the candidate text.
`None` from the verifier means no declaration with that name is directly
followed by a matching unlabelled `for` on the given source line. A purity flag set without a reason
usually means a new expression kind reached the default arm, which counts as an
unknown call effect on purpose.

## Scenarios

### what makes a builder fresh

<details>
<summary>Advanced: accepts an empty typed array that is filled by the loop</summary>

#### accepts an empty typed array that is filled by the loop

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Verify the out/x/items site of a function that builds a fresh array
   - Expected: site.matched_hir_pair is true
   - Expected: site.builder_is_fresh_array is true
   - Expected: site.iter_is_linear_seq is true
   - Expected: site.aliases_input is false
   - Expected: site.post_or_other_mutation is false
   - Expected: vf_clean(site.purity) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
step("Verify the out/x/items site of a function that builds a fresh array")
val site = vf_default_site(vf_module(vf_fresh_src()), "f_fresh")
expect(site.matched_hir_pair).to_equal(true)
expect(site.builder_is_fresh_array).to_equal(true)
expect(site.iter_is_linear_seq).to_equal(true)
expect(site.aliases_input).to_equal(false)
expect(site.post_or_other_mutation).to_equal(false)
expect(vf_clean(site.purity)).to_equal(true)
```

</details>


</details>

#### rejects an array that starts with an element

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Verify a builder declared as [0] instead of []
   - Expected: site.matched_hir_pair is true
   - Expected: site.builder_is_fresh_array is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
step("Verify a builder declared as [0] instead of []")
val site = vf_default_site(vf_module(vf_fresh_src()), "f_seeded")
expect(site.matched_hir_pair).to_equal(true)
expect(site.builder_is_fresh_array).to_equal(false)
```

</details>

<details>
<summary>Advanced: finds no site when the declaration is missing or has no loop after it</summary>

#### finds no site when the declaration is missing or has no loop after it

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Ask for a builder name the function never declares
   - Expected: vf_site(m, "f_fresh", "missing", "x", "items").? is false
- Ask for a builder that is the last statement of its function
   - Expected: vf_site(m, "f_no_loop", "out", "x", "items").? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
val m = vf_module(vf_fresh_src())
step("Ask for a builder name the function never declares")
expect(vf_site(m, "f_fresh", "missing", "x", "items").?).to_equal(false)
step("Ask for a builder that is the last statement of its function")
expect(vf_site(m, "f_no_loop", "out", "x", "items").?).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: answers only for the loop on the given source line</summary>

#### answers only for the loop on the given source line

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Ask about map_one with the line of its `for` (line 3)
   - Expected: verify_hir_builder_in_block_v1(ctx.function.body, ctx, "out", "x", "items", 3).? is true
- Ask about the same names on the declaration line and on a line after the loop
   - Expected: verify_hir_builder_in_block_v1(ctx.function.body, ctx, "out", "x", "items", 2).? is false
   - Expected: verify_hir_builder_in_block_v1(ctx.function.body, ctx, "out", "x", "items", 5).? is false
- Ask about a builder that ends its block with the loop on another line
   - Expected: verify_hir_builder_in_block_v1(tail_for, ctx, "out", "x", "items", 2).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
val m = vf_module(vf_map_src())
val ctx = vf_ctx(m, "map_one")
step("Ask about map_one with the line of its `for` (line 3)")
expect(verify_hir_builder_in_block_v1(ctx.function.body, ctx, "out", "x", "items", 3).?).to_equal(true)
step("Ask about the same names on the declaration line and on a line after the loop")
expect(verify_hir_builder_in_block_v1(ctx.function.body, ctx, "out", "x", "items", 2).?).to_equal(false)
expect(verify_hir_builder_in_block_v1(ctx.function.body, ctx, "out", "x", "items", 5).?).to_equal(false)
step("Ask about a builder that ends its block with the loop on another line")
val out_id = vf_sym(ctx, "out")
val loop_b = vf_block([], Some(vf_method(vf_var(out_id), "push", [vf_var(vf_sym(ctx, "x"))])))
val tail_for = vf_block(
    [vf_let(out_id, vf_arr_ty(), vf_empty_lit())],
    Some(vf_for(vf_sym(ctx, "x"), vf_var(vf_sym(ctx, "items")), loop_b, None)))
expect(verify_hir_builder_in_block_v1(tail_for, ctx, "out", "x", "items", 2).?).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: finds a builder declared inside a nested block statement or with the loop as the block value</summary>

#### finds a builder declared inside a nested block statement or with the loop as the block value

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Wrap the builder and its loop in a block statement after an unrelated block statement
   - Expected: vf_hand_site(ctx, nested).? is true
- Make the loop the value of the block that declares the builder
   - Expected: tail_site.matched_hir_pair is true
   - Expected: tail_site.post_or_other_mutation is false
- Declare the builder under a symbol id the context does not know
   - Expected: vf_hand_site(ctx, unknown_let).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
val ctx = vf_ctx(vf_module(vf_map_src()), "map_one")
val inner = vf_map_block(ctx, vf_var(vf_sym(ctx, "x")), None, [])
step("Wrap the builder and its loop in a block statement after an unrelated block statement")
val nested = vf_block([vf_block_stmt(vf_block([], None)), vf_block_stmt(inner)], None)
expect(vf_hand_site(ctx, nested).?).to_equal(true)
step("Make the loop the value of the block that declares the builder")
val out_id = vf_sym(ctx, "out")
val loop_b = vf_block([], Some(vf_method(vf_var(out_id), "push", [vf_var(vf_sym(ctx, "x"))])))
val tail_for = vf_block(
    [vf_let(out_id, vf_arr_ty(), vf_empty_lit())],
    Some(vf_for(vf_sym(ctx, "x"), vf_var(vf_sym(ctx, "items")), loop_b, None)))
val tail_site = vf_hand_site(ctx, tail_for).unwrap()
expect(tail_site.matched_hir_pair).to_equal(true)
expect(tail_site.post_or_other_mutation).to_equal(false)
step("Declare the builder under a symbol id the context does not know")
val unknown_let = vf_block([vf_let(9999, vf_arr_ty(), vf_empty_lit()), vf_stmt(vf_int(1))], None)
expect(vf_hand_site(ctx, unknown_let).?).to_equal(false)
```

</details>


</details>

### a user method that only looks like push

#### matches the push call by name but never calls the struct builder fresh

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Verify a loop that calls Bag.push, a user method
   - Expected: site.matched_hir_pair is true
   - Expected: site.builder_is_fresh_array is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S13
step("Verify a loop that calls Bag.push, a user method")
val site = vf_default_site(vf_module(vf_fresh_src()), "f_bag")
expect(site.matched_hir_pair).to_equal(true)
expect(site.builder_is_fresh_array).to_equal(false)
```

</details>

#### names the stdlib Array.push row by its registered symbol id

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Look up the append symbol in the default perf lint registry
   - Expected: reg contains `PERF_LINT_ARRAY_APPEND_SYM`
   - Expected: row.stable_name equals `Array.push`
   - Expected: row.explicit_argument_count equals `1)  # oracle: Array<T>.push(T) takes one explicit argument`
   - Expected: reg.is_structurally_valid() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S13
step("Look up the append symbol in the default perf lint registry")
val reg = default_perf_lint_registry_v1()
expect(reg.contains(PERF_LINT_ARRAY_APPEND_SYM)).to_equal(true)
val row = reg.lookup(PERF_LINT_ARRAY_APPEND_SYM).unwrap()
expect(row.stable_name).to_equal("Array.push")
expect(row.explicit_argument_count).to_equal(1)  # oracle: Array<T>.push(T) takes one explicit argument
expect(reg.is_structurally_valid()).to_equal(true)
```

</details>

### which loop bodies count as a single push

#### accepts push and append on the builder and nothing else

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Verify a body that calls append on the builder
   - Expected: vf_default_site(m, "b_append").matched_hir_pair is true
- Verify a body that pushes into a different array
   - Expected: other.matched_hir_pair is false
   - Expected: other.purity.has_unknown_call_effect is true
- Verify a body that calls another method name on the builder
   - Expected: vf_default_site(m, "b_add").matched_hir_pair is false
- Verify a push with two arguments and a push with a named argument
   - Expected: vf_default_site(m, "b_two_args").matched_hir_pair is false
   - Expected: vf_default_site(m, "b_named").matched_hir_pair is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
val m = vf_module(vf_body_src())
step("Verify a body that calls append on the builder")
expect(vf_default_site(m, "b_append").matched_hir_pair).to_equal(true)
step("Verify a body that pushes into a different array")
val other = vf_default_site(m, "b_other")
expect(other.matched_hir_pair).to_equal(false)
expect(other.purity.has_unknown_call_effect).to_equal(true)
step("Verify a body that calls another method name on the builder")
expect(vf_default_site(m, "b_add").matched_hir_pair).to_equal(false)
step("Verify a push with two arguments and a push with a named argument")
expect(vf_default_site(m, "b_two_args").matched_hir_pair).to_equal(false)
expect(vf_default_site(m, "b_named").matched_hir_pair).to_equal(false)
```

</details>

#### rejects bodies with more than one statement or no expression

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Verify a body with two pushes
   - Expected: vf_default_site(m, "b_two_stmts").matched_hir_pair is false
- Verify a body that only declares a local
   - Expected: vf_default_site(m, "b_let").matched_hir_pair is false
- Verify a body that declares two locals
   - Expected: vf_default_site(m, "b_lets").matched_hir_pair is false
- Verify a hand-built body whose only push is a statement, not the block value
   - Expected: vf_hand_site(ctx, block).unwrap().matched_hir_pair is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
val m = vf_module(vf_body_src())
step("Verify a body with two pushes")
expect(vf_default_site(m, "b_two_stmts").matched_hir_pair).to_equal(false)
step("Verify a body that only declares a local")
expect(vf_default_site(m, "b_let").matched_hir_pair).to_equal(false)
step("Verify a body that declares two locals")
expect(vf_default_site(m, "b_lets").matched_hir_pair).to_equal(false)
step("Verify a hand-built body whose only push is a statement, not the block value")
val ctx = vf_ctx(vf_module(vf_map_src()), "map_one")
val out_id = vf_sym(ctx, "out")
val stmt_body = vf_block([vf_stmt(vf_method(vf_var(out_id), "push", [vf_var(vf_sym(ctx, "x"))]))], None)
val block = vf_block([
    vf_let(out_id, vf_arr_ty(), vf_empty_lit()),
    vf_stmt(vf_for(vf_sym(ctx, "x"), vf_var(vf_sym(ctx, "items")), stmt_body, None))
], Some(vf_var(out_id)))
expect(vf_hand_site(ctx, block).unwrap().matched_hir_pair).to_equal(true)
```

</details>

<details>
<summary>Advanced: declines a loop with another variable, a label or an unknown induction symbol</summary>

#### declines a loop with another variable, a label or an unknown induction symbol

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Ask for loop variable y while the loop binds x
   - Expected: vf_site(m, "map_one", "out", "y", "items").? is false
- Give the same loop the label outer
   - Expected: vf_hand_site(ctx, vf_map_block(ctx, vf_int(1), Some("outer"), [])).? is false
- Bind the loop to an induction symbol the context does not know
   - Expected: vf_hand_site(ctx, block).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
val m = vf_module(vf_map_src())
step("Ask for loop variable y while the loop binds x")
expect(vf_site(m, "map_one", "out", "y", "items").?).to_equal(false)
val ctx = vf_ctx(m, "map_one")
step("Give the same loop the label outer")
expect(vf_hand_site(ctx, vf_map_block(ctx, vf_int(1), Some("outer"), [])).?).to_equal(false)
step("Bind the loop to an induction symbol the context does not know")
val out_id = vf_sym(ctx, "out")
val loop_b = vf_block([], Some(vf_method(vf_var(out_id), "push", [vf_int(1)])))
val block = vf_block([
    vf_let(out_id, vf_arr_ty(), vf_empty_lit()),
    vf_stmt(vf_for(9998, vf_var(vf_sym(ctx, "items")), loop_b, None))
], None)
expect(vf_hand_site(ctx, block).?).to_equal(false)
```

</details>


</details>

### what makes an iteration source a linear sequence

#### accepts an array parameter and refuses text, globals, literals and other names

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Verify a loop over an [i64] parameter
   - Expected: vf_default_site(m, "i_param").iter_is_linear_seq is true
- Verify a loop over a text parameter
   - Expected: vf_site(m, "i_text", "out", "c", "s").unwrap().iter_is_linear_seq is false
- Verify a loop over a module-level array, whose type the function context does not hold
   - Expected: vf_site(m, "i_global", "out", "x", "ITEMS").unwrap().iter_is_linear_seq is false
- Verify a loop over an array literal
   - Expected: vf_site(m, "i_literal", "out", "x", "[1, 2, 3]").unwrap().iter_is_linear_seq is false
- Verify the array-parameter loop against a different source text
   - Expected: vf_site(m, "i_param", "out", "x", "rows").unwrap().iter_is_linear_seq is false
- Verify a hand-built loop over a symbol the context does not know
   - Expected: vf_hand_site(ctx, block).unwrap().iter_is_linear_seq is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S17
val m = vf_module(vf_iter_src())
step("Verify a loop over an [i64] parameter")
expect(vf_default_site(m, "i_param").iter_is_linear_seq).to_equal(true)
step("Verify a loop over a text parameter")
expect(vf_site(m, "i_text", "out", "c", "s").unwrap().iter_is_linear_seq).to_equal(false)
step("Verify a loop over a module-level array, whose type the function context does not hold")
expect(vf_site(m, "i_global", "out", "x", "ITEMS").unwrap().iter_is_linear_seq).to_equal(false)
step("Verify a loop over an array literal")
expect(vf_site(m, "i_literal", "out", "x", "[1, 2, 3]").unwrap().iter_is_linear_seq).to_equal(false)
step("Verify the array-parameter loop against a different source text")
expect(vf_site(m, "i_param", "out", "x", "rows").unwrap().iter_is_linear_seq).to_equal(false)
step("Verify a hand-built loop over a symbol the context does not know")
val ctx = vf_ctx(vf_module(vf_map_src()), "map_one")
val out_id = vf_sym(ctx, "out")
val loop_b = vf_block([], Some(vf_method(vf_var(out_id), "push", [vf_int(1)])))
val block = vf_block([
    vf_let(out_id, vf_arr_ty(), vf_empty_lit()),
    vf_stmt(vf_for(vf_sym(ctx, "x"), vf_var(9997), loop_b, None))
], None)
expect(vf_hand_site(ctx, block).unwrap().iter_is_linear_seq).to_equal(false)
```

</details>

#### classifies resolved sequence types through references and isolation

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Classify array, slice, &array, isolated slice, &i64 and text
   - Expected: hir_type_is_linear_seq_v1(vf_arr_ty()) is true
   - Expected: hir_type_is_linear_seq_v1(vf_ty(HirTypeKind.Slice(vf_int_ty()))) is true
   - Expected: hir_type_is_linear_seq_v1(vf_ty(HirTypeKind.Ref(vf_arr_ty(), false))) is true
   - Expected: hir_type_is_linear_seq_v1(vf_ty(HirTypeKind.Isolated(vf_ty(HirTypeKind.Slice(vf_int_ty()))))) is true
   - Expected: hir_type_is_linear_seq_v1(vf_ty(HirTypeKind.Ref(vf_int_ty(), false))) is false
   - Expected: hir_type_is_linear_seq_v1(vf_ty(HirTypeKind.Str)) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S17
step("Classify array, slice, &array, isolated slice, &i64 and text")
expect(hir_type_is_linear_seq_v1(vf_arr_ty())).to_equal(true)
expect(hir_type_is_linear_seq_v1(vf_ty(HirTypeKind.Slice(vf_int_ty())))).to_equal(true)
expect(hir_type_is_linear_seq_v1(vf_ty(HirTypeKind.Ref(vf_arr_ty(), false)))).to_equal(true)
expect(hir_type_is_linear_seq_v1(vf_ty(HirTypeKind.Isolated(vf_ty(HirTypeKind.Slice(vf_int_ty())))))).to_equal(true)
expect(hir_type_is_linear_seq_v1(vf_ty(HirTypeKind.Ref(vf_int_ty(), false)))).to_equal(false)
expect(hir_type_is_linear_seq_v1(vf_ty(HirTypeKind.Str))).to_equal(false)
```

</details>

### input aliasing

<details>
<summary>Advanced: reports a loop that reads the builder it fills</summary>

#### reports a loop that reads the builder it fills

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Verify a loop over out that pushes into out
   - Expected: vf_site(m, "f_iter_self", "out", "x", "out").unwrap().aliases_input is true
- Verify the fresh loop when the candidate text names the builder as its source
   - Expected: vf_site(m, "f_fresh", "out", "x", "out").unwrap().aliases_input is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S03
val m = vf_module(vf_fresh_src())
step("Verify a loop over out that pushes into out")
expect(vf_site(m, "f_iter_self", "out", "x", "out").unwrap().aliases_input).to_equal(true)
step("Verify the fresh loop when the candidate text names the builder as its source")
expect(vf_site(m, "f_fresh", "out", "x", "out").unwrap().aliases_input).to_equal(true)
```

</details>


</details>

### purity facts of the pushed value

<details>
<summary>Advanced: leaves every fact clear for the loop variable, literals and immutable scalars</summary>

#### leaves every fact clear for the loop variable, literals and immutable scalars

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Push x plus an immutable i64 parameter
   - Expected: vf_clean(vf_default_site(m, "p_scalar").purity) is true
- Push x plus an immutable &i64 parameter
   - Expected: vf_clean(vf_default_site(m, "p_ref").purity) is true
- Push the negated loop variable
   - Expected: vf_clean(vf_default_site(m, "p_neg").purity) is true
- Push a text interpolating only the loop variable
   - Expected: vf_clean(vf_default_site(m, "p_text").purity) is true
- Push a plain symbol reference to x and an uninterpolated text
   - Expected: vf_clean(vf_hand_purity(ctx, vf_node(HirExprKind.Var(SymbolId(id: vf_sym(ctx, "x")))))) is true
   - Expected: vf_clean(vf_hand_purity(ctx, vf_node(HirExprKind.StringLit("a", None)))) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
val m = vf_module(vf_purity_src())
step("Push x plus an immutable i64 parameter")
expect(vf_clean(vf_default_site(m, "p_scalar").purity)).to_equal(true)
step("Push x plus an immutable &i64 parameter")
expect(vf_clean(vf_default_site(m, "p_ref").purity)).to_equal(true)
step("Push the negated loop variable")
expect(vf_clean(vf_default_site(m, "p_neg").purity)).to_equal(true)
step("Push a text interpolating only the loop variable")
expect(vf_clean(vf_default_site(m, "p_text").purity)).to_equal(true)
val ctx = vf_ctx(vf_module(vf_map_src()), "map_one")
step("Push a plain symbol reference to x and an uninterpolated text")
expect(vf_clean(vf_hand_purity(ctx, vf_node(HirExprKind.Var(SymbolId(id: vf_sym(ctx, "x"))))))).to_equal(true)
expect(vf_clean(vf_hand_purity(ctx, vf_node(HirExprKind.StringLit("a", None))))).to_equal(true)
```

</details>


</details>

#### flags a read of a mutable or unknown variable as a mutable capture

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Push x plus a var local declared before the builder
   - Expected: vf_default_site(m, "p_mutable").purity.reads_mutable_or_unknown_var is true
- Push a text that interpolates that var local
   - Expected: vf_default_site(m, "p_text_mutable").purity.reads_mutable_or_unknown_var is true
- Push x plus a &mut i64 parameter and x plus a &[i64] parameter
   - Expected: vf_default_site(m, "p_mut_ref").purity.reads_mutable_or_unknown_var is true
   - Expected: vf_default_site(m, "p_ref_array").purity.reads_mutable_or_unknown_var is true
- Push a hand-built reference to a symbol the context does not know
   - Expected: vf_hand_purity(ctx, vf_var(9996)).reads_mutable_or_unknown_var is true
- Add an immutable parameter of type &mut i64 and push it
   - Expected: vf_hand_purity(cell_ctx, vf_var(9989)).reads_mutable_or_unknown_var is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S01
val m = vf_module(vf_purity_src())
step("Push x plus a var local declared before the builder")
expect(vf_default_site(m, "p_mutable").purity.reads_mutable_or_unknown_var).to_equal(true)
step("Push a text that interpolates that var local")
expect(vf_default_site(m, "p_text_mutable").purity.reads_mutable_or_unknown_var).to_equal(true)
step("Push x plus a &mut i64 parameter and x plus a &[i64] parameter")
expect(vf_default_site(m, "p_mut_ref").purity.reads_mutable_or_unknown_var).to_equal(true)
expect(vf_default_site(m, "p_ref_array").purity.reads_mutable_or_unknown_var).to_equal(true)
step("Push a hand-built reference to a symbol the context does not know")
val map_m = vf_module(vf_map_src())
val ctx = vf_ctx(map_m, "map_one")
expect(vf_hand_purity(ctx, vf_var(9996)).reads_mutable_or_unknown_var).to_equal(true)
step("Add an immutable parameter of type &mut i64 and push it")
var f = vf_function(map_m, "map_one")
var cell = f.params[0]
cell.name = "cell"
cell.symbol = SymbolId(id: 9989)
cell.is_mutable = false
cell.type_ = vf_ty(HirTypeKind.Ref(vf_int_ty(), true))
f.params = [f.params[0], cell]
val cell_ctx = build_hir_fn_perf_context_v1(map_m, f, false)
expect(vf_hand_purity(cell_ctx, vf_var(9989)).reads_mutable_or_unknown_var).to_equal(true)
```

</details>

#### flags a value that reads the builder itself

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Push out.len() into out
   - Expected: vf_default_site(vf_module(vf_purity_src()), "p_builder").purity.refs_builder is true
- Push a plain symbol reference to out
   - Expected: vf_hand_purity(ctx, vf_node(HirExprKind.Var(SymbolId(id: vf_sym(ctx, "out"))))).refs_builder is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S04
step("Push out.len() into out")
expect(vf_default_site(vf_module(vf_purity_src()), "p_builder").purity.refs_builder).to_equal(true)
step("Push a plain symbol reference to out")
val ctx = vf_ctx(vf_module(vf_map_src()), "map_one")
expect(vf_hand_purity(ctx, vf_node(HirExprKind.Var(SymbolId(id: vf_sym(ctx, "out"))))).refs_builder).to_equal(true)
```

</details>

#### flags calls, method calls and unmodelled expressions as unknown effects

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Push the result of a free function call
   - Expected: vf_default_site(m, "p_call").purity.has_unknown_call_effect is true
- Push the result of a method call on x
   - Expected: vf_default_site(m, "p_method").purity.has_unknown_call_effect is true
- Push an index read, which the purity scan does not model
   - Expected: vf_default_site(m, "p_index").purity.has_unknown_call_effect is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S11
val m = vf_module(vf_purity_src())
step("Push the result of a free function call")
expect(vf_default_site(m, "p_call").purity.has_unknown_call_effect).to_equal(true)
step("Push the result of a method call on x")
expect(vf_default_site(m, "p_method").purity.has_unknown_call_effect).to_equal(true)
step("Push an index read, which the purity scan does not model")
expect(vf_default_site(m, "p_index").purity.has_unknown_call_effect).to_equal(true)
```

</details>

#### flags try, unwrap and throw as a possible failure

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Push parse(x)? and x!
   - Expected: vf_default_site(m, "p_try").purity.has_try_or_throw is true
   - Expected: vf_default_site(m, "p_unwrap").purity.has_try_or_throw is true
- Push a hand-built throw of x
   - Expected: vf_hand_purity(ctx, vf_node(HirExprKind.Throw(vf_var(vf_sym(ctx, "x"))))).has_try_or_throw is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S05
val m = vf_module(vf_purity_src())
step("Push parse(x)? and x!")
expect(vf_default_site(m, "p_try").purity.has_try_or_throw).to_equal(true)
expect(vf_default_site(m, "p_unwrap").purity.has_try_or_throw).to_equal(true)
step("Push a hand-built throw of x")
val ctx = vf_ctx(vf_module(vf_map_src()), "map_one")
expect(vf_hand_purity(ctx, vf_node(HirExprKind.Throw(vf_var(vf_sym(ctx, "x"))))).has_try_or_throw).to_equal(true)
```

</details>

#### flags await and yield as suspension

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Push an await of x, a yield of x and a bare yield
   - Expected: vf_hand_purity(ctx, vf_node(HirExprKind.Await(x))).has_await_or_yield is true
   - Expected: vf_hand_purity(ctx, vf_node(HirExprKind.Yield(Some(x)))).has_await_or_yield is true
   - Expected: vf_hand_purity(ctx, vf_node(HirExprKind.Yield(None))).has_await_or_yield is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S11
val ctx = vf_ctx(vf_module(vf_map_src()), "map_one")
val x = vf_var(vf_sym(ctx, "x"))
step("Push an await of x, a yield of x and a bare yield")
expect(vf_hand_purity(ctx, vf_node(HirExprKind.Await(x))).has_await_or_yield).to_equal(true)
expect(vf_hand_purity(ctx, vf_node(HirExprKind.Yield(Some(x)))).has_await_or_yield).to_equal(true)
expect(vf_hand_purity(ctx, vf_node(HirExprKind.Yield(None))).has_await_or_yield).to_equal(true)
```

</details>

#### flags return, break and continue as an early exit

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Push a return of x and a bare return
   - Expected: vf_hand_purity(ctx, vf_node(HirExprKind.Return(Some(x)))).has_inner_return is true
   - Expected: vf_hand_purity(ctx, vf_node(HirExprKind.Return(None))).has_inner_return is true
- Push a break and a continue
   - Expected: vf_hand_purity(ctx, vf_node(HirExprKind.Break("", None))).has_break_or_continue is true
   - Expected: vf_hand_purity(ctx, vf_node(HirExprKind.Continue(None))).has_break_or_continue is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S12
val ctx = vf_ctx(vf_module(vf_map_src()), "map_one")
val x = vf_var(vf_sym(ctx, "x"))
step("Push a return of x and a bare return")
expect(vf_hand_purity(ctx, vf_node(HirExprKind.Return(Some(x)))).has_inner_return).to_equal(true)
expect(vf_hand_purity(ctx, vf_node(HirExprKind.Return(None))).has_inner_return).to_equal(true)
step("Push a break and a continue")
expect(vf_hand_purity(ctx, vf_node(HirExprKind.Break("", None))).has_break_or_continue).to_equal(true)
expect(vf_hand_purity(ctx, vf_node(HirExprKind.Continue(None))).has_break_or_continue).to_equal(true)
```

</details>

### mutation of the builder after the loop

#### treats len, is_empty, iter and unrelated statements as reads

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Verify a function that reads out three ways and calls unrelated code
   - Expected: vf_post_mut(m, "q_reads") is false
- Verify a function that ends with the loop and returns nothing
   - Expected: vf_post_mut(m, "q_unit") is false
- Verify a function that assigns, loops and waits without touching out
   - Expected: vf_post_mut(m, "q_assign_plain") is false
   - Expected: vf_post_mut(m, "q_for_plain") is false
   - Expected: vf_post_mut(m, "q_while_plain") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S06
val m = vf_module(vf_post_src())
step("Verify a function that reads out three ways and calls unrelated code")
expect(vf_post_mut(m, "q_reads")).to_equal(false)
step("Verify a function that ends with the loop and returns nothing")
expect(vf_post_mut(m, "q_unit")).to_equal(false)
step("Verify a function that assigns, loops and waits without touching out")
expect(vf_post_mut(m, "q_assign_plain")).to_equal(false)
expect(vf_post_mut(m, "q_for_plain")).to_equal(false)
expect(vf_post_mut(m, "q_while_plain")).to_equal(false)
```

</details>

#### reports method calls, escapes and aliases of the builder

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Verify out.pop() and out.clone().len() after the loop
   - Expected: vf_post_mut(m, "q_pop") is true
   - Expected: vf_post_mut(m, "q_clone_len") is true
- Verify out passed to a method and to a function, directly and wrapped
   - Expected: vf_post_mut(m, "q_log_arg") is true
   - Expected: vf_post_mut(m, "q_log_clone") is true
   - Expected: vf_post_mut(m, "q_keep") is true
   - Expected: vf_post_mut(m, "q_keep_wrap") is true
- Verify out.pop() on either side of an operator and under a negation
   - Expected: vf_post_mut(m, "q_left") is true
   - Expected: vf_post_mut(m, "q_right") is true
   - Expected: vf_post_mut(m, "q_neg") is true
- Verify val alias = out, out = [1] and n = out.pop()
   - Expected: vf_post_mut(m, "q_alias") is true
   - Expected: vf_post_mut(m, "q_assign_self") is true
   - Expected: vf_post_mut(m, "q_assign_rhs") is true
- Verify out used as a later loop source, loop body and while condition or body
   - Expected: vf_post_mut(m, "q_for_iter") is true
   - Expected: vf_post_mut(m, "q_for_body") is true
   - Expected: vf_post_mut(m, "q_while_cond") is true
   - Expected: vf_post_mut(m, "q_while_body") is true
- Verify a function that returns out.clone()
   - Expected: vf_post_mut(m, "q_tail_clone") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S06
val m = vf_module(vf_post_src())
step("Verify out.pop() and out.clone().len() after the loop")
expect(vf_post_mut(m, "q_pop")).to_equal(true)
expect(vf_post_mut(m, "q_clone_len")).to_equal(true)
step("Verify out passed to a method and to a function, directly and wrapped")
expect(vf_post_mut(m, "q_log_arg")).to_equal(true)
expect(vf_post_mut(m, "q_log_clone")).to_equal(true)
expect(vf_post_mut(m, "q_keep")).to_equal(true)
expect(vf_post_mut(m, "q_keep_wrap")).to_equal(true)
step("Verify out.pop() on either side of an operator and under a negation")
expect(vf_post_mut(m, "q_left")).to_equal(true)
expect(vf_post_mut(m, "q_right")).to_equal(true)
expect(vf_post_mut(m, "q_neg")).to_equal(true)
step("Verify val alias = out, out = [1] and n = out.pop()")
expect(vf_post_mut(m, "q_alias")).to_equal(true)
expect(vf_post_mut(m, "q_assign_self")).to_equal(true)
expect(vf_post_mut(m, "q_assign_rhs")).to_equal(true)
step("Verify out used as a later loop source, loop body and while condition or body")
expect(vf_post_mut(m, "q_for_iter")).to_equal(true)
expect(vf_post_mut(m, "q_for_body")).to_equal(true)
expect(vf_post_mut(m, "q_while_cond")).to_equal(true)
expect(vf_post_mut(m, "q_while_body")).to_equal(true)
step("Verify a function that returns out.clone()")
expect(vf_post_mut(m, "q_tail_clone")).to_equal(true)
```

</details>

#### looks into if branches, lambdas, blocks and computed callees

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Add an if whose condition, then branch or else branch pops out
   - Expected: vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.If(vf_pop(out_id), vf_block([], None), None)))]) is true
   - Expected: vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.If(flag, pop_block, None)))]) is true
   - Expected: vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.If(flag, vf_block([], None), Some(pop_block))))]) is true
- Add an if that leaves out alone, with and without an else branch
   - Expected: vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.If(flag, vf_block([], None), Some(vf_block([], None)))))]) is false
   - Expected: vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.If(flag, vf_block([], None), None)))]) is false
- Add a lambda that captures out and one that captures items
   - Expected: vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.Lambda([], lam_body, [SymbolId(id: out_id)])))]) is true
   - Expected: vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.Lambda([], lam_body, [SymbolId(id: vf_sym(ctx, "items"))])))]) is false
- Add a block expression and a block statement that pop out, and an empty block statement
   - Expected: vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.Block(pop_block)))]) is true
   - Expected: vf_hand_post(ctx, [vf_block_stmt(pop_block)]) is true
   - Expected: vf_hand_post(ctx, [vf_block_stmt(vf_block([], None))]) is false
- Add a call whose callee expression pops out
   - Expected: vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.Call(vf_pop(out_id), [], [])))]) is true
- Add an assignment whose target expression pops out
   - Expected: vf_hand_post(ctx, [assign]) is true
- Add a sum of two literals
   - Expected: vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.Binary(HirBinOp.Add, vf_int(1), vf_int(2))))]) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S06
val ctx = vf_ctx(vf_module(vf_map_src()), "map_one")
val out_id = vf_sym(ctx, "out")
val pop_block = vf_block([vf_stmt(vf_pop(out_id))], None)
val flag = vf_var(vf_sym(ctx, "items"))
step("Add an if whose condition, then branch or else branch pops out")
expect(vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.If(vf_pop(out_id), vf_block([], None), None)))])).to_equal(true)
expect(vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.If(flag, pop_block, None)))])).to_equal(true)
expect(vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.If(flag, vf_block([], None), Some(pop_block))))])).to_equal(true)
step("Add an if that leaves out alone, with and without an else branch")
expect(vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.If(flag, vf_block([], None), Some(vf_block([], None)))))])).to_equal(false)
expect(vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.If(flag, vf_block([], None), None)))])).to_equal(false)
step("Add a lambda that captures out and one that captures items")
val lam_body = vf_int(1)
expect(vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.Lambda([], lam_body, [SymbolId(id: out_id)])))])).to_equal(true)
expect(vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.Lambda([], lam_body, [SymbolId(id: vf_sym(ctx, "items"))])))])).to_equal(false)
step("Add a block expression and a block statement that pop out, and an empty block statement")
expect(vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.Block(pop_block)))])).to_equal(true)
expect(vf_hand_post(ctx, [vf_block_stmt(pop_block)])).to_equal(true)
expect(vf_hand_post(ctx, [vf_block_stmt(vf_block([], None))])).to_equal(false)
step("Add a call whose callee expression pops out")
expect(vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.Call(vf_pop(out_id), [], [])))])).to_equal(true)
step("Add an assignment whose target expression pops out")
val assign = HirStmt(kind: HirStmtKind.Assign(vf_pop(out_id), None, vf_int(1)), span: vf_span())
expect(vf_hand_post(ctx, [assign])).to_equal(true)
step("Add a sum of two literals")
expect(vf_hand_post(ctx, [vf_stmt(vf_node(HirExprKind.Binary(HirBinOp.Add, vf_int(1), vf_int(2))))])).to_equal(false)
```

</details>

### the function context

#### marks a function nogc from its effect region or from its source header

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Build the context of an ordinary function with no source header flag
   - Expected: build_hir_fn_perf_context_v1(m, f, false).is_nogc is false
- Build it with the @nogc header flag from the source text
   - Expected: build_hir_fn_perf_context_v1(m, f, true).is_nogc is true
- Build it for the same function placed in the nogc effect region
   - Expected: build_hir_fn_perf_context_v1(m, region_fn, false).is_nogc is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-S18
val m = vf_module(vf_map_src())
val f = vf_function(m, "map_one")
step("Build the context of an ordinary function with no source header flag")
expect(build_hir_fn_perf_context_v1(m, f, false).is_nogc).to_equal(false)
step("Build it with the @nogc header flag from the source text")
expect(build_hir_fn_perf_context_v1(m, f, true).is_nogc).to_equal(true)
step("Build it for the same function placed in the nogc effect region")
var region_fn = f
region_fn.effect_region = "nogc"
expect(build_hir_fn_perf_context_v1(m, region_fn, false).is_nogc).to_equal(true)
```

</details>

#### collects local types through every nested block kind

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Place locals inside a loop, an if with an else, an if without one, a block expression and a block statement
   - Expected: ctx.sym_types.contains_key(id) is true
- Check that those unnamed locals add no named binding
   - Expected: ctx.binding_types.contains_key("") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-D02
val m = vf_module(vf_map_src())
var f = vf_function(m, "map_one")
val flag = vf_int(1)
step("Place locals inside a loop, an if with an else, an if without one, a block expression and a block statement")
val in_loop = vf_block([vf_let(9991, vf_int_ty(), vf_int(1))], None)
val in_then = vf_block([vf_let(9992, vf_int_ty(), vf_int(1))], None)
val in_else = vf_block([vf_let(9993, vf_int_ty(), vf_int(1))], None)
val in_block = vf_block([vf_let(9994, vf_int_ty(), vf_int(1))], Some(vf_int(1)))
val in_stmt = vf_block([vf_let(9995, vf_int_ty(), vf_int(1))], None)
f.body = vf_block([
    vf_stmt(vf_node(HirExprKind.Loop(in_loop, None))),
    vf_stmt(vf_node(HirExprKind.If(flag, in_then, Some(in_else)))),
    vf_stmt(vf_node(HirExprKind.If(flag, vf_block([], None), None))),
    vf_stmt(vf_node(HirExprKind.Block(in_block))),
    vf_block_stmt(in_stmt)
], None)
val ctx = build_hir_fn_perf_context_v1(m, f, false)
for id in [9991, 9992, 9993, 9994, 9995]:
    expect(ctx.sym_types.contains_key(id)).to_equal(true)
step("Check that those unnamed locals add no named binding")
expect(ctx.binding_types.contains_key("")).to_equal(false)
```

</details>

#### keeps an unnamed parameter's binding when a local reuses its symbol

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Rename the items parameter to the empty name and declare an i64 local with its symbol
   - Expected: ctx.ambiguous_names.contains_key("") is false
   - Expected: hir_type_is_linear_seq_v1(ctx.binding_types[""]) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-D02
val m = vf_module(vf_map_src())
var f = vf_function(m, "map_one")
step("Rename the items parameter to the empty name and declare an i64 local with its symbol")
var p = f.params[0]
p.name = ""
f.params = [p]
f.body = vf_block([vf_let(p.symbol.id, vf_int_ty(), vf_int(1))], None)
val ctx = build_hir_fn_perf_context_v1(m, f, false)
expect(ctx.ambiguous_names.contains_key("")).to_equal(false)
expect(hir_type_is_linear_seq_v1(ctx.binding_types[""])).to_equal(true)
```

</details>

### receiver bindings for the repeated-scan cost rule

#### answers only for a name bound once to an array or slice

**Manual warnings:**
- invalid capture metadata value: statistics (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Ask about the [i64] parameter
   - Expected: fn_ctx_has_linear_seq_binding_v1(Some(ctx), "items") is true
- Ask about the text parameter
   - Expected: fn_ctx_has_linear_seq_binding_v1(Some(ctx), "label") is false
- Ask about tmp, declared in two separate loops
   - Expected: ctx.ambiguous_names.contains_key("tmp") is true
   - Expected: fn_ctx_has_linear_seq_binding_v1(Some(ctx), "tmp") is false
- Ask about a name the function never binds
   - Expected: fn_ctx_has_linear_seq_binding_v1(Some(ctx), "nope") is false
- Ask without a function context
   - Expected: fn_ctx_has_linear_seq_binding_v1(None, "items") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PA-D02
# @req REQ-PA-S13
val ctx = vf_ctx(vf_module(vf_dup_src()), "d_dup")
step("Ask about the [i64] parameter")
expect(fn_ctx_has_linear_seq_binding_v1(Some(ctx), "items")).to_equal(true)
step("Ask about the text parameter")
expect(fn_ctx_has_linear_seq_binding_v1(Some(ctx), "label")).to_equal(false)
step("Ask about tmp, declared in two separate loops")
expect(ctx.ambiguous_names.contains_key("tmp")).to_equal(true)
expect(fn_ctx_has_linear_seq_binding_v1(Some(ctx), "tmp")).to_equal(false)
step("Ask about a name the function never binds")
expect(fn_ctx_has_linear_seq_binding_v1(Some(ctx), "nope")).to_equal(false)
step("Ask without a function context")
expect(fn_ctx_has_linear_seq_binding_v1(None, "items")).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 27 |
| Active scenarios | 27 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
