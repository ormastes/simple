# Typed Forwarding Metadata (HirForwardDecl) Acceptance Specification

> Pins the C2/M4 typed forwarding metadata contract for `HirForwardDecl` and `hir_forward_lowering`, proving byte-for-byte parity with the text generator and explicit reporting of unrepresented forwarding forms while T15 remains blocked on native parser grammar.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Typed Forwarding Metadata (HirForwardDecl) Acceptance Specification

Pins the C2/M4 typed forwarding metadata contract for `HirForwardDecl` and `hir_forward_lowering`, proving byte-for-byte parity with the text generator and explicit reporting of unrepresented forwarding forms while T15 remains blocked on native parser grammar.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler / HIR |
| Status | Active |
| Requirements | `t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07` |
| Plan | `doc/03_plan/compiler/forwarding/zero_cost_layers_c0_c5_staged_implementation_plan_2026-08-07.md` |
| Design | `doc/05_design/language/forwarding/layer_forwarding_and_layer_eq_types.md` |
| Bug | `doc/08_tracking/bug/t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07.md` |
| Source | `test/03_system/compiler/hir/hir_forward_decl_acceptance_spec.spl` |
| Updated | 2026-12-13 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`HirForwardDecl` is the design's staged replacement for the text-level
forwarding generator in `src/app/desugar/forwarding.spl`. It is deliberately
kept (not deleted) on `release/1.0.0`: the design names it the intended
representation, and the generator stays the fallback until each phase's
collapse is proven.

This acceptance spec pins the contract a future parser/HIR wiring (C2/M4)
must preserve:

- A class-body `alias fn` / `alias me` lowers to a populated typed node with a
  class-qualified logical symbol, last-dot receiver projection, receiver mode,
  parameter list and distinct 1-based join-point ids.
- The typed node reproduces the text generator's forwarder byte-for-byte.
- Forms this slice cannot represent (plain `fn name = target`, trait alias,
  blanket alias) are reported, never silently dropped. This is the exact
  boundary that keeps T15 blocked: no native grammar exists for these forms.

## Examples

```simple
val decls = lower_forward_decls(stack_source())
val typed = forwarder_text(decls[0], "    ") + "\n" + forwarder_text(decls[1], "    ")
```

**Requirements:** `t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07`
**Design:** `doc/05_design/language/forwarding/layer_forwarding_and_layer_eq_types.md` (s4, s6 item 4)
**Plan:** `doc/03_plan/compiler/forwarding/zero_cost_layers_c0_c5_staged_implementation_plan_2026-08-07.md` (M4 = C2)
**Bug:** `doc/08_tracking/bug/t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07.md`

## Scenarios

### HirForwardDecl acceptance: typed forwarding metadata contract

#### lowers class-body alias declarations into populated typed nodes

- Given a class with an `alias fn` and an `alias me` forwarding declaration
- Then two typed HirForwardDecl nodes are produced in source order
   - Expected: decls.len() equals `2`
   - Expected: decls[0].logical_symbol equals `Stack.len`
   - Expected: decls[0].receiver_projection equals `inner`
   - Expected: decls[0].target_symbol equals `len`
   - Expected: decls[0].is_me is false
   - Expected: decls[0].params.len() equals `0`
- And the `alias me` node keeps its receiver mode, parameters and last-dot projection
   - Expected: decls[1].logical_symbol equals `Stack.push`
   - Expected: decls[1].receiver_projection equals `inner.items`
   - Expected: decls[1].target_symbol equals `push`
   - Expected: decls[1].is_me is true
   - Expected: decls[1].params.len() equals `1`
   - Expected: decls[1].params[0] equals `item`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Given a class with an `alias fn` and an `alias me` forwarding declaration")
val decls = lower_forward_decls(stack_source())
step("Then two typed HirForwardDecl nodes are produced in source order")
expect(decls.len()).to_equal(2)
expect(decls[0].logical_symbol).to_equal("Stack.len")
expect(decls[0].receiver_projection).to_equal("inner")
expect(decls[0].target_symbol).to_equal("len")
expect(decls[0].is_me).to_equal(false)
expect(decls[0].params.len()).to_equal(0)
step("And the `alias me` node keeps its receiver mode, parameters and last-dot projection")
expect(decls[1].logical_symbol).to_equal("Stack.push")
expect(decls[1].receiver_projection).to_equal("inner.items")
expect(decls[1].target_symbol).to_equal("push")
expect(decls[1].is_me).to_equal(true)
expect(decls[1].params.len()).to_equal(1)
expect(decls[1].params[0]).to_equal("item")
```

</details>

#### assigns distinct 1-based join-point ids for AOP advice targeting

- Given the same class source
- Then join-point ids are the 1-based emission index
   - Expected: decls[0].logical_join_point_id equals `1`
   - Expected: decls[1].logical_join_point_id equals `2`
- And layer-view and effect slots stay unset until M6 tables exist
   - Expected: decls[0].layer_view_map equals `0`
   - Expected: decls[1].effect_summary equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Given the same class source")
val decls = lower_forward_decls(stack_source())
step("Then join-point ids are the 1-based emission index")
expect(decls[0].logical_join_point_id).to_equal(1)
expect(decls[1].logical_join_point_id).to_equal(2)
step("And layer-view and effect slots stay unset until M6 tables exist")
expect(decls[0].layer_view_map).to_equal(0)
expect(decls[1].effect_summary).to_equal(0)
```

</details>

#### reproduces the text generator's forwarders byte-for-byte

- Given the typed nodes and the authoritative text generator output for one source
- Then rendering the typed nodes equals the generated delegation source
   - Expected: typed equals `generated_forwarders(src)`
   - Expected: typed contains `    me push(item):`
   - Expected: typed contains `        self.inner.items.push(item)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Given the typed nodes and the authoritative text generator output for one source")
val src = stack_source()
val decls = lower_forward_decls(src)
val typed = forwarder_text(decls[0], "    ") + "\n" + forwarder_text(decls[1], "    ")
step("Then rendering the typed nodes equals the generated delegation source")
expect(typed).to_equal(generated_forwarders(src))
expect(typed).to_contain("    me push(item):")
expect(typed).to_contain("        self.inner.items.push(item)")
```

</details>

#### reports unrepresentable forwarding forms instead of dropping them

- Given a plain `fn name = target` alias plus trait and blanket class aliases
- Then no typed node is produced for them
   - Expected: lower_forward_decls(src).len() equals `0`
- And every one is reported by name as not yet representable
   - Expected: missing.len() equals `3`
   - Expected: missing contains `fn alias_name = target`
   - Expected: missing contains `alias Drawable = inner`
   - Expected: missing contains `alias inner`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Given a plain `fn name = target` alias plus trait and blanket class aliases")
val src = "fn target(x: i64) -> i64:\n    x + 1\n\nfn alias_name = target\n\nclass W:\n    val inner: Inner\n    alias Drawable = inner\n    alias inner\n"
step("Then no typed node is produced for them")
expect(lower_forward_decls(src).len()).to_equal(0)
step("And every one is reported by name as not yet representable")
val missing = unrepresented_forward_forms(src)
expect(missing.len()).to_equal(3)
expect(missing).to_contain("fn alias_name = target")
expect(missing).to_contain("alias Drawable = inner")
expect(missing).to_contain("alias inner")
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


## Related Documentation

- **Requirements:** `t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07`
- **Plan:** `doc/03_plan/compiler/forwarding/zero_cost_layers_c0_c5_staged_implementation_plan_2026-08-07.md`
- **Design:** `doc/05_design/language/forwarding/layer_forwarding_and_layer_eq_types.md`
- **Bug:** `doc/08_tracking/bug/t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07.md`


</details>
