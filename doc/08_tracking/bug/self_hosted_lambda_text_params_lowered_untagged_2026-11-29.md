# Self-hosted lambdas passed as `fn(text) -> text` receive text args and captures untagged; P3b dyn-lib packaging fails

- Status: fixed upstream by `5c1fcf2254a` ("preserve text tag and fn lambda param
  types across lambda lifting", 2026-11-28, after the frozen p3p3 tree
  `be698e8279c`). The p3p3 lane applies that fix plus a packaging `@workaround`.
- Severity: P1. It silently miscompiles every lambda that takes or captures `text`.
- Found: 2026-11-29, p3p3 lane (`/home/yoon/dev/p3p3-lane-20261128`), aarch64 Linux

## Observation

P3b (Stage 3 built by P3a) lowered all 1648/1648 modules with 0 failures and
1522 objects, and then failed at packaging:

```
error: focused native-build: library-unit dyn-lib packaging failed: src/app/simple.sdn: missing manifest
```

The file exists. P3a's packaging code (`library_unit_dynlib_v1.spl`) passes a
lambda `fn(dir: text) -> text` (capturing `root`/`ws`) to
`library_unit_manifest_closure_v1`. P3a was compiled by Stage 2, so the lambda
reads a wrong path and returns "".

Reproducer (`closure_probe.spl`, built with `native-build`; Stage 2 and P3a
produce the same output):

```
v1_nocapture_expr=[210653908763953/x]            # "{dir}/x" with dir = "a": dir arrives as a raw integer
v2_capture_expr=[210653908782881/210653908763953] # captured text is untagged too
v5_block_val_if_read_len=0                        # file_read through the lambda reads nothing
v7_direct_call_len=232                            # the same lambda called directly works
```

A named top-level function passed as `fn(text) -> text` works under Stage 2
(`named_loader_len=232`).

## Why P3a worked and P3b did not

P3a's packaging ran inside Stage 2, whose own lambdas are not affected. P3b's
packaging ran inside P3a, whose lambdas Stage 2 had miscompiled. Every binary
built by an affected producer carries the defect, including the full CLI (P4).

## Handling in the lane

- Backported `5c1fcf2254a` into the frozen tree, so binaries built by the next
  P3a are correct.
- `@workaround` in `library_unit_dynlib_v1.spl`: a named loader
  `_dynlib_load_manifest_at_base_v1` plus module global
  `_g_dynlib_manifest_base_v1` replaces both `load_manifest` lambdas. This lets
  a P3a built by the unfixed Stage 2 still package.
- P3a was rebuilt (`build-p3a2`), then P3b and P4 run on top of it.

Remove the workaround once Stage 2 itself is rebuilt with `5c1fcf2254a`.

## Related: frozen-tree full-CLI HIR breakage (P4, 4 modules)

- Bug id: `frozen_be698e8_web_render_hir_breakage_2026-11-29`. The three
  frozen-tree workaround tags in the p3p3 lane patch cite this id, and this
  section is its record.
- Release status: none of these workarounds is on `release/1.0.0`.
  - The two web-render items are already correct on release.
  - The `engine2d` `var` narrowing is fixed by #12756 (seed HIR) and #12758 (MIR).
  - Release still carries an untagged `active.unwrap()` from #12682 / `f94e04db1a9`, tracked as
    `option_narrow_trait_field_assign_empty_owner_2026-11-29`.

The full-CLI closure (P4 from P3a) also fails on the frozen tree:
- `simple_web_html_layout_renderer_paint_gradients_text`: `_ttf_fallback_scale`
  is called but undefined. `origin/release/1.0.0` defines it; backported.
- `simple_web_html_layout_renderer_layout_engine:5908`: `st.contain_layout` and
  `st.contain_paint` are not fields of the style type in this tree. Replaced
  with the attribute readers (`node_contain_layout`,
  `contain_value_contains_paint`).
- `simple_web_html_layout_renderer_paint_raster`: fails only because the module
  above it was dropped.
- `engine2d/engine.spl:1736`: after an `is_none()` early return,
  `var parent = active` is not narrowed from `VulkanBackend?`, and
  `self.backend = parent` fails in MIR with "missing native trait
  implementation: RenderBackend for" (empty type name). The `val` sibling at
  :1705 is fine. Worked around with `active.unwrap()`. Still open as a compiler
  bug: flow narrowing of `var` bindings, and the empty type name in the
  diagnostic. Upstream source is unchanged.

## 2026-12-01: the named-loader workaround is not enough (P3b run 7c)

P3b run 7c (P3a building the frozen tree with the `@workaround` in
`library_unit_dynlib_v1.spl:1257`) compiled 1522/1522 objects (787 reused,
735 rebuilt, 0 failed). Packaging still failed with
`src/app/simple.sdn: missing manifest`. Replacing the lambda with a named
function did not help, because the loader is still passed as a
`fn(text) -> text` value and P3a still drops the text tag of its argument.

The same objects, packaged by the Rust seed interpreter (diagnostic) and
hand-linked, produce a P3b binary (sha256 `24817aea…8322`) whose
`lambda_probe` prints the correct `lambda_text=[r/a/x]`. P3a printed
`205262053860033/a/x` for the same probe. So the miscompile is in P3a's code
generation, and the fixed source compiles correctly once the compiler
compiling it is itself fixed. Sanity on that binary: hello, mini_check
`executed=3 failed=0`, and binop_probe all pass.
