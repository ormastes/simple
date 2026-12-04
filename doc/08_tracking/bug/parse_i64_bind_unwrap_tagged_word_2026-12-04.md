# `parse_i64()` in an untyped optional join, then `!`, returned the tagged word (8 * n) natively

- **Id:** parse_i64_bind_unwrap_tagged_word_2026-12-04
- **Severity:** P1 while present. The value was silently wrong, and the SCV
  reaper deleted live staging dirs because of it.
- **Status:** fixed in source on `release/1.0.0` by `39faf6bdd6a`
  (2026-11-28). The fix is the `join_untyped_optional_arms` hunk. This record
  adds the reproduction, the producer evidence, and a regression spec for the
  shapes the reaper and the lease reclaimer use.
- **Observed:** 2026-12-04, Linux aarch64, P4 `final5` binary. See
  `scv_first_chunk_staging_removed_p4_2026-12-01.md`.

## Runtime ABI (unchanged, intended)

`parse_i64`, `parse_int`, `parse_i32` and text `to_int` are typed `i64?`.
At the runtime boundary they are a *flat nullable tagged word*, not an Option
box. Three implementations of `rt_string_parse_int` follow this contract:

| implementation | location | success | failure |
|----------------|----------|---------|---------|
| C | `src/runtime/runtime_native.c:25223` | `rt_value_int(n)`, i.e. `n << 3` | `rt_core_nil()` (3) |
| Rust | `src/compiler_rust/runtime/src/value/collections.rs:7455` | `RuntimeValue::from_int(n)` | `RuntimeValue::NIL` |
| Simple core | `src/runtime/simple_core/core_string.spl:1896` | tagged int | `3` |

A failure covers empty text, a bare sign, a non-digit and overflow. It is
never reported as 0 or -1.

`rt_unwrap_or_self` (`runtime_native.c:7842`) unwraps only a canonical
Option handle (enum id 1). Any other word, including a tagged int, comes back
unchanged.

The MIR is told to decode it:
- `method_calls_literals.spl:5620` emits `rt_string_parse_int`.
- `:5689-5697` marks the result as a runtime-value local with HIR type
  `Optional(i64)`.

## Root cause: optional-join lowering marked a tagged word as a canonical handle

The code that `final5` was compiled from (`be698e8279c`) does not bind the
parse result directly. It binds it through an untyped `if` join:

```
val owner_pid = if parts.len() >= 4: parts[2].parse_i64() else: nil
if owner_pid != nil and owner_pid! > 0 and not process_exists(owner_pid!) and dir_remove(...):
```

Before `39faf6bdd6a`, `join_untyped_optional_arms`
(`src/compiler/50.mir/mir_lowering_stmts.spl:5322`) treated a join whose arms
were all optional-typed (`saw_bare == false`) as "every value arm is already
the canonical handle". It typed the merge slot `i64?`, set
`option_value_locals[dest] = true`, and emitted no conversion.

The `parse_i64()` arm is not a handle; it is the flat tagged word. `!`
(`expr_dispatch.spl:9900-9901`) decodes only when the base is NOT in
`option_value_locals`, so it skipped `decode_runtime_value`, and
`rt_unwrap_or_self(n << 3)` returned `8n`.

`39faf6bdd6a` added `saw_flat_rv_optional` (`mir_lowering_stmts.spl:5343`,
`:5370`, `:5413`). A join with a flat-RV arm now goes through
`normalize_flat_rv_optional_handle` (`switch_operators_calls.spl:1350`):
- an existing handle is left unchanged;
- RT_NIL becomes `None`;
- any other word becomes `Some(decode_runtime_value(word))`.

The same commit applied the same normalisation in `ensure_option_handle` for
declared-`T?` locals (`switch_operators_calls.spl:880`).

### Reproduction across producers (native, 2026-12-04)

The probe is the be698 reaper shape, with the call replaced by an identity
function. It was built in this worktree with `SIMPLE_BOOTSTRAP=1
native-build`, under `MemoryMax=8G`:

```
fn reaper_join(name: text) -> i64:
    val parts = name.split(".")
    val owner_pid = if parts.len() >= 4: parts[2].parse_i64() else: nil
    if owner_pid != nil and owner_pid! > 0:
        return pid_echo(owner_pid!)
    -1
# reaper_join(".tmp.12345.x"), reaper_join(".tmp.x"), reaper_join(".tmp.bad.x")
```

| producer | source | has `39faf6bdd6a` | `.tmp.12345.x` | short | bad |
|----------|--------|-------------------|----------------|-------|-----|
| p3p3-lane P3a `480241e1…` (the producer of `final5`) | `be698e8279c` + `frozen-tree-workarounds-20261129.patch` (patch does not touch this) | no | **98760** (= 8 x 12345) | -1 | -1 |
| p4clean P3b `d958a425…` | `0353b6db094` + `d8a7dd2ff7a` | yes | **12345** | -1 | -1 |

Both binaries were copied read-only from their lanes. The output binaries are
`e107c0b6e59e640c…` (P3a) and `8682afd3b2ea9a02…` (P3b). The same
`option_value_locals`-without-conversion shape appears in the `final5`
disassembly of
`lib.scv.compile_snapshot_retention_v1.scv_compile_snapshot_recover_v1`
(`libsimple-std.so`, `llvm-objdump-23 -d`):

```
187e468  bl rt_string_parse_int      ; no rt_enum_id / rt_enum_new follows
187e474  bl rt_is_some               ; owner_pid != nil
187e48c  bl rt_unwrap_or_self        ; owner_pid!  -> cmp x0,#0 directly (no decode)
187e4fc  bl rt_unwrap_or_self        ; owner_pid!  -> straight into process_exists
187e52c  bl ...process_ops.process_exists
```

A direct bind (`val p = s.parse_i64(); p!`) is **not** affected, even on the
pre-fix P3a. Its probe printed `bind_bang=12345`, `reaper=4242` (direct-bind
reaper), `lease=7009`, `loop=33` and `ifval=55`. The earlier doc's quote
`val owner_pid = parts[2].parse_i64()` is the clean-P4 form. The `final5`
source used the join.

## Census: text-to-number builtins

"native" means a P3b (post-fix, release-lineage) native probe printed the
correct value. "static" means the row was established by reading only.

| builtin | MIR symbol | ABI shape | typed | status |
|---------|------------|-----------|-------|--------|
| `parse_i64` | `rt_string_parse_int` | tagged int or RT_NIL | `i64?` | **affected pre-`39faf6bdd6a`** (untyped join). Native, correct on release lineage for: bind `!`, direct `!`, `.unwrap()`, `??`, None `??`, untyped join, typed `i64?` join (`!`, `??`, None), `var` reassignment, passing as an `i64?` parameter, returning from a `-> i64?` function, a loop and `if val`. `!` on None aborts (`PANIC`, rc 1) |
| `parse_int`, `parse_i32` | `rt_string_parse_int` | same | `i64?` | same lowering. Native correct (`?? -1` gives 42) |
| text `to_int` | `rt_string_parse_int` via `mir_text_parse_int_alias_v1` (#14153) | same | `i64?` | static on release. P3b predates #14153, where `to_int` was lenient: `"z".to_int() ?? -1` printed 0 there. That is the old total semantics, not this defect |
| erased-receiver `to_int` | `rt_any_to_int_opt` (`method_calls_literals.spl:3845`) | same for text, tagged int for numbers | `i64?` | static: marked and typed exactly like `parse_i64`, so the same normalisation applies |
| `to_i64` | `rt_string_to_int_lenient` | raw `i64`, total | `i64` | not optional; pinned raw (`:5671`). Not affected |
| `parse_f64`, `parse_float`, `parse_f64_safe` | `rt_string_to_float` | tagged float or RT_NIL | `f64?` | same flat-RV class. Native correct for bind `!` (2.5). Join rows are in `optional_join_parse_i64_spec.spl` |
| `to_float`, `to_f64`, `to_f32` | `rt_string_to_float` + `rt_value_as_float` | decoded at the call | `f64` | not optional. Not affected |
| free function `std.common.text.parse_i64` | `lib.common.text.parse_i64` | raw `i64` (-1 on failure) | `i64` | separate class (method call bound to the free function): `text_parse_i64_method_binds_free_fn_in_stage2_2026-12-01.md` |

## Same-shape call sites

- `src/compiler/80.driver/cache/shared_generation_store.spl:376-386` binds
  directly and does not join (`val owner_pid = owner_fields[1].parse_i64()`,
  then `is_none()` / `!`). The pre-fix producer handles that shape correctly:
  P3a's `lease=7009` row is this shape. It is unchanged.
- `src/lib/scv/compile_snapshot_retention_v1.spl`: since `f763c570503` there
  is no Option on the path.

## Cost

`normalize_flat_rv_optional_handle` runs only where a flat-RV result meets an
untyped optional join or a declared-`T?` sink. On the present path it costs
one `rt_enum_id` call plus one `rt_enum_new` allocation. A direct bind then
`!` costs one `rt_value_as_int_wide` call and allocates nothing. This record
changes no code.

## Regression evidence

`test/01_unit/compiler/mir/parse_i64_bind_unwrap_tag_spec.spl` covers:
- **shapes:** the be698 reaper join, the direct-bind reaper, the lease shape,
  bind then `!`, direct `!`, `.unwrap()`, `??`, a loop, `var` reassignment, a
  typed `i64?` join, and `if val`;
- **boundaries:** 0, 3, a negative value, and i64 max;
- **negatives:** malformed and overflowing text is `None`, never 0 or -1.
  `!` on `None` aborts; this runs in a child process,
  `test/fixture/spec/parse_i64_bang_none_fixture.spl`;
- **other builtins:** `parse_int`, `parse_i32` and text `to_int`.

`optional_join_parse_i64_spec.spl` (from `39faf6bdd6a`) covers the join
matrix.

**Evidence class: interpreter lane.** On this host `bin/simple` is the Rust
seed (`bin/local/simple`, sha256 `1d9d1ae141b9cf55…`, 54,601,824 B,
2026-12-04 11:43). It lowers through Rust and never had the defect, so the
spec is green there (5/5) without proving the MIR fix. The red-to-green
proof is the native producer table above. That is diagnostic evidence:
neither producer is a build of the `46e434ba92b` tip itself, and no native
compiler built from that exact tip exists on this host.
