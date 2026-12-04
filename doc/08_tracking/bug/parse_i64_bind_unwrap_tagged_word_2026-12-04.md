# `val p = s.parse_i64()` then `p!` returned the tagged word (8 * n) natively

- **Id:** parse_i64_bind_unwrap_tagged_word_2026-12-04
- **Severity:** P1 when present (silent wrong value; the SCV reaper deleted
  live staging dirs). **Status:** fixed in source on `release/1.0.0` by
  `39faf6bdd6a` (2026-11-28). This record adds a regression spec for the
  direct-bind shapes, which the fix commit's spec did not cover.
- **Observed:** 2026-12-04, Linux aarch64, P4 `final5` binary. See
  `scv_first_chunk_staging_removed_p4_2026-12-01.md`.

## Runtime ABI (unchanged, intended)

`parse_i64` / `parse_int` / `parse_i32` / text `to_int` are typed `i64?`. At
the runtime boundary they are a *flat nullable tagged word*, not an Option
box:

- `rt_string_parse_int` (`src/runtime/runtime_native.c:25223`,
  `src/compiler_rust/runtime/src/value/collections.rs:7455`,
  `src/runtime/simple_core/core_string.spl:1896`) returns `rt_value_int(n)`
  (`n << 3`), or `rt_core_nil()` (3) for empty, sign-only, non-digit or
  overflowing text. It never returns 0 or -1 for a failure.
- `rt_unwrap_or_self` (`runtime_native.c:7842`) unwraps only a canonical
  Option handle (enum id 1). Any other word, including a tagged int, comes
  back unchanged.

So the MIR must decode the tag after an unwrap. It is told to:
`method_calls_literals.spl:5620` emits `rt_string_parse_int`, and `:5689-5697`
marks the result as a runtime-value local with HIR type `Optional(i64)`.

## Root cause: lowering provenance, not the runtime signature

The `!` arm (`expr_dispatch.spl:9824-9965`) decodes through
`decode_runtime_value` (`rt_value_as_int_wide`) only when the base local is
runtime-value-marked **and not** in `option_value_locals`
(`expr_dispatch.spl:9900-9901`). A local in `option_value_locals` is assumed
to be a canonical handle. Its payload goes through `enum_payload_value` with
no untag.

Before `39faf6bdd6a`, `ensure_option_handle`
(`switch_operators_calls.spl:880`) handled a local whose declared HIR type is
already `Optional` by setting `option_value_locals[local] = true` and
returning the same local. It emitted no code. A flat-RV parse result is
`Optional(i64)` by declaration, so any path that reached
`ensure_option_handle` flagged the tagged word as a canonical handle. Every
later `!`, `.unwrap()` or `??` then read `rt_unwrap_or_self(n << 3) = 8n`.

`39faf6bdd6a` changed that branch to
`normalize_flat_rv_optional_handle` (`switch_operators_calls.spl:1350`). It
leaves a real handle unchanged, turns RT_NIL into `None`, and turns any other
word into `Some(decode_runtime_value(word))`. The same commit applied the
same normalisation to untyped if/elif/match joins
(`mir_lowering_stmts.spl:5243`).

`final5` matches the pre-fix shape exactly. Its objects were compiled by the
P4-lane P3a producer, whose tree does not contain `39faf6bdd6a`
(`be698e8279c` + lane patches; `git merge-base --is-ancestor 39faf6bdd6a
be698e8279c` is false). In
`lib.scv.compile_snapshot_retention_v1.scv_compile_snapshot_recover_v1`
(`libsimple-std.so`, `llvm-objdump-23 -d`):

```
187e468  bl rt_string_parse_int      ; result stored to [sp,#0x38], no rt_enum_id / rt_enum_new
187e474  bl rt_is_some               ; owner_pid != nil
187e48c  bl rt_unwrap_or_self        ; owner_pid!  -> compared `> 0` directly (cmp x0,#0)
187e4fc  bl rt_unwrap_or_self        ; owner_pid!  -> passed straight to process_exists
187e52c  bl ...process_ops.process_exists
```

There is no `rt_value_as_int_wide` call and no `asr #3` between either unwrap
and its use. That is consistent with an `option_value_locals` flag and no
conversion.

## Producers on this host

| producer | built from | has `39faf6bdd6a` |
|----------|------------|-------------------|
| P4-lane P3a (compiled `final5`) | pre-`be698e8279c` lane tree | no |
| p4clean P3b `d958a425…` (compiles the current P4) | `0353b6db094` + `d8a7dd2ff7a` | yes |
| p4clean earlier source `5cdbf19f94d` | release | yes |
| `origin/release/1.0.0` `46e434ba92b` | — | yes |

## Census: text-to-number builtins

| builtin | MIR symbol | ABI shape | typed | status on release |
|---------|------------|-----------|-------|-------------------|
| `parse_i64` / `parse_int` / `parse_i32` | `rt_string_parse_int` | tagged int or RT_NIL | `i64?` | correct: runtime-value mark at :5689; normalised by `39faf6bdd6a` |
| text `to_int` | `rt_string_parse_int` (`mir_text_parse_int_alias_v1`, #14153) | same | `i64?` | correct, same path |
| erased-receiver `to_int` | `rt_any_to_int_opt` (`method_calls_literals.spl:3845`) | same (text) / tagged int (numbers) | `i64?` | marked and typed `Optional(i64)` the same way, so covered by the same normalisation |
| `to_i64` | `rt_string_to_int_lenient` | raw `i64`, total | `i64` | not optional; pinned raw at :5671. Not affected |
| `parse_f64` / `parse_float` / `parse_f64_safe` | `rt_string_to_float` | tagged float or RT_NIL | `f64?` | marked runtime-value and `Optional(f64)` (:5675). Decode is `rt_value_as_float`. Join rows are already in `optional_join_parse_i64_spec.spl` |
| `to_float` / `to_f64` / `to_f32` | `rt_string_to_float` + `rt_value_as_float` | decoded at the call | `f64` | not optional. Not affected |
| free fn `std.common.text.parse_i64` | `lib.common.text.parse_i64` | raw `i64` (-1 on failure) | `i64` | separate defect class: a method call binding the free function. See `text_parse_i64_method_binds_free_fn_in_stage2_2026-12-01.md` |

## Same-shape call sites

- `src/compiler/80.driver/cache/shared_generation_store.spl:376-386`:
  `owner_pid!` and `owner_start!` feed `rt_process_is_running` and the
  start-identity compare. With 8x values an expired lease of a live owner
  would read as dead and be reclaimed. That needs a producer without
  `39faf6bdd6a`. No current producer on this host lacks it, so it is left
  unchanged; the root fix covers it.
- `src/lib/scv/compile_snapshot_retention_v1.spl`: no Option on the path
  since `f763c570503`.

## Cost

`normalize_flat_rv_optional_handle` runs only where a flat-RV parse result
reaches a declared-`T?` sink or an untyped optional join. It costs one
`rt_enum_id` call plus one `rt_enum_new` allocation on the present path. The
plain `val p = s.parse_i64(); p!` path keeps the runtime-value mark and
decodes with one `rt_value_as_int_wide` call, with no allocation. This
record changes no code.

## Regression evidence

- `test/01_unit/compiler/mir/parse_i64_bind_unwrap_tag_spec.spl` covers:
  - shapes: bind then `!`, direct `!`, `.unwrap()`, `??`, the reaper shape
    (`!= nil and p! > 0`, then a call), the lease shape (`is_none() or
    p! <= 0`), a for loop, `var` reassignment, a typed `i64?` join, and
    `if val`;
  - edges: 0, 3, negative values, and i64 max;
  - negatives: `"x"`, `""`, `"12a"` and overflow are `None`, never 0 or -1;
    `!` on `None` aborts in a child process
    (`test/fixture/spec/parse_i64_bang_none_fixture.spl`);
  - the same contract for `parse_int`, `parse_i32` and text `to_int`.

  **Evidence class: interpreter lane.** On this host `bin/simple` is the Rust
  seed (`bin/local/simple`, sha256 `1d9d1ae141b9cf55…`, 54,601,824 B,
  2026-12-04 11:43), which lowers through Rust and never had the defect. The
  spec is 5/5 green there. It is not a red-to-green proof of the MIR fix.
- **Native, diagnostic (2026-12-04).** Built with the p4clean P3b producer,
  copied read-only: sha256 `d958a42545c31c48…`, source `0353b6db094` +
  `d8a7dd2ff7a`, which contains `39faf6bdd6a`. Built in this worktree with
  `SIMPLE_BOOTSTRAP=1 native-build` under `MemoryMax=8G`. The probe is the
  spec's shapes as one untracked `main`. Output binary sha256
  `f19395dbd22a3b01…`. Its output:

  ```
  bind_bang=12345  direct_bang=12345  unwrap=12345  coalesce=12345
  coalesce_none=-1  reaper=4242  lease=7009  to_int=42  parse_int=42
  parse_i32=42  is_none_bad=true  zero=0  loop=33  ifval=55
  before-unwrap
  PANIC: called `!` force-unwrap on a nil Option        (rc=1)
  ```

  In the disassembly, each `rt_unwrap_or_self` on the reaper path is followed
  by `bl rt_value_as_int_wide` before the call that consumes the pid. In
  `final5` that decode is missing.

  This is diagnostic evidence. The producer is a release-lineage build
  "diagnostic-with-workaround", not a build of `46e434ba92b` itself; no
  native compiler built from this exact tip exists on the host.
