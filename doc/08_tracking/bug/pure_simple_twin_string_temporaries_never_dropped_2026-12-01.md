# Pure-Simple compiler twin never drops string `+` or interpolation temporaries

Date: 2026-12-01. Found by: Lane K2 (`work/perf-interp-string-drops-20261201`).
Status: fixed in the twin by Lane P (PR pending). Severity: performance (memory retention), no wrong values.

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

## Fix (Lane P, 2026-12-01, `work/fix-twin-string-drops-20261201`)

Status: fixed in the pure-Simple twin, pending review/landing.

- `coerce_concat_operand` marks the scalar renders it makes
  (`rt_raw_{i64,u64,bool,f64}_to_string`, `rt_char_from_code`) in a new
  per-function set `fresh_text_temps` (`mir_lowering_types.spl`). It never
  marks `rt_value_to_string` / `rt_to_string`: the C runtime returns a string
  argument unchanged, so their result may be the caller's string.
- The `+` arm and `+=` (`expr_dispatch.spl`, `mir_lowering_stmts.spl`) and
  `lower_string_interpolation` emit `rt_string_free` right after each
  `rt_strcat_tagged` for every consumed operand that is fresh: a render this
  concat made, the chain's previous intermediate, an interpolation segment,
  or a marked local whose HIR operand is itself a `+` or an interpolated
  literal. Named locals, fields, params, captures, and returned, stored or
  appended values are never freed. The chain's final result is never freed.
- Twin-specific: interpolation literal segments are built by `rt_string_new`
  at run time (the seed's are constants), so consumed segments are freed too
  (a no-op on 0/1-byte segments, which come from the shared cache).
- An explicit call, not `MirInstKind.Drop`: Drop is a no-op in LLVM codegen.
- `string_builder_opt` sinks those frees below the concat's copy-back, so the
  opt-in builder rewrite still matches and frees after the push.
- Not ported: the seed's `rt_value_format_string` argument drop. The twin
  lowers `"v={x:.2}!"` with no renderer and no concat at all (only
  `rt_string_char_count` appears), so nothing is freed; the spec pins that.
- Not freed yet: the right-hand interpolation of `s += "x{i}"`.
  `lower_compound_combine` gets no HIR expression, so only scalars it renders
  itself are freed.
- Freestanding runtime: `bm_rt.spl` / `bm_rt32.spl` define a no-op
  `rt_string_free` (the arena has no per-object free), and the symbol is in
  `baremetal_runtime_symbol_names_v1`. The live EFI boot check was not run.
  The Rust runtime's `rt_string_free` also refuses shared and unregistered
  strings.

Pins:
- `test/01_unit/compiler/mir/string_temp_drop_spec.spl`: 11 MIR cases on both
  `SIMPLE_BOOTSTRAP` paths. Each asserts zero MIR lowering errors.
- One LLVM-IR case, on the default path only, checks that each free takes the
  producer's own handle.
- 8 of the 12 cases fail on the base source.
- A new `string_builder_opt_spec.spl` case.

Stage 2 evidence (aarch64, LLVM backend, `native-build --opt-level=0`):
fix binary sha256 `36f98ff3348c5d29` (Stage 2 of `d5a3bd7165b`); base
binary Lane G `stage2_after3` sha256 `67d65eaf74be676d` (Stage 2 of
`a3e583d09f6`, 8 commits off this base, no string-lowering change).

| probe | base peak RSS | fix peak RSS |
|---|---|---|
| Lane K `"k{i}_v"` x 200,000 | 45,924 KB | 14,572 KB |
| `"k{i}_v"` + `"a" + t + "b{i}"` x 200,000 | 99,732 KB | 28,012 KB |
| `terminal_ansi_throughput` | 8,044 KB | 2,224 KB |

All 17 cross-language workloads plus a lifetime probe (let-bound
interpolation, param, field, capture, returned, appended and `+=` values
reused after concatenation) produce byte-identical stdout under both
binaries. `json_parse_serialize` SEGVs (rc 139) under BOTH, pre-existing.

Residual (not measured further): the `"k{i}_v"` probe still keeps ~12 MB,
most likely the named local `t`, which the twin never releases (no
named-local ownership; the seed handles it in its string-overwrite pass).

The Stage 2 run reached `stage2-compiler-tests` and stopped there about 8
minutes in, with `VERDICT — ABORTED ... exit=143 signal=TERM`. Cause not
determined: the matrix log ends after its RSS-cap and timeout lines. Its
tree RSS cap of 41.9 GB is above the 18 GB scope `MemoryMax`. Lane G's base
run recorded the same verdict at the same step. Stage 2 itself was built and
admitted.
