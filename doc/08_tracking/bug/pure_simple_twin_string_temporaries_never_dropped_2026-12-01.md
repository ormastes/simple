# Pure-Simple compiler twin never drops string `+` or interpolation temporaries

Date: 2026-12-01. Found by: Lane K2 (`work/perf-interp-string-drops-20261201`).
Status: open. Severity: performance (memory retention), no wrong values.

## Divergence

The Rust seed drops compiler-created string temporaries after they are
consumed, in both lanes (AOT and JIT):

- string `+`: `src/compiler_rust/compiler/src/mir/lower/lowering_expr_ops.rs`
  (`left_fresh` / `right_fresh` -> `MirInst::Drop` after `rt_string_concat`);
- interpolation `"k{i}_v"`: `src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs`
  (`fresh_string_args` -> `MirInst::Drop` after `rt_string_concat`; JIT-only
  until Lane K2, which ungated it. Argument drops of `rt_value_to_string` /
  `rt_value_format_string` stay JIT-only, gated by `block_array_release`).

Freshness is one predicate, `is_fresh_string_expr`
(`src/compiler_rust/compiler/src/mir/lower/array_move.rs`). A conversion
call is fresh only when its source is a concrete scalar: the C runtime's
`rt_to_string` returns a string argument unchanged, so an `ANY`, `text?` or
generic piece is never dropped.

The pure-Simple twin emits no drop for either shape:

- `+` on text: `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:7726`
  emits `rt_strcat_tagged`, no `rt_string_free` of a fresh operand;
- interpolation: `lower_string_interpolation`
  (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:4040`) chains
  `emit_interpolation_concat` (`:4025`, `rt_strcat_tagged`), no drop of the
  intermediate results or of rendered scalar pieces.

So both shapes retain every intermediate on a pure-Simple build. Measured on
the seed before the Lane K2 fix: `val t = "k{i}_v"` x 200,000 = 31.6 MB peak
RSS vs 14.9 MB for the `+` form
(`doc/03_plan/runtime/memory_analysis/string_temporaries_reclaim.md` section 3).
The twin is expected to sit at or above the 31.6 MB figure for both forms.

## Why not fixed in the same lane

There is no `+` drop in the twin to reuse, so the fix is new ownership code,
not a port of one gate. It also needs a Stage 2 binary to verify, and the
twin's text values pass through raw `char*` / tagged-handle coercions
(`rt_interp_cstr`, `bootstrap_coerce_to_raw_str`) whose freshness rules
differ from the seed's.

## Fix sketch

1. Port `is_fresh_string_expr` as a HIR predicate in `50.mir` with the same
   rule: concat results and conversions of concrete scalar types only.
2. After each `rt_strcat_tagged` in the `+` arm and in
   `emit_interpolation_concat`, emit `rt_string_free` of each fresh operand.
3. Keep `60.mir_opt/mir_opt/string_builder_opt.spl` relocating that free to
   after the builder push (seed precedent: `1e013967380`).
4. Pin with the seed's negative cases:
   `src/compiler_rust/compiler/src/mir/lower/tests/string_interp_drop_tests.rs`.
