# Native: `if val` over an absent integer option takes the present branch

**Status:** CLOSED (P1) — verified 2026-12-28 on Stage-2 `stage2-84423ba4/simple` (`1a6d7cd03374`, LLVM): `absent_option_binding` 8/8 types + `absent_small_optional` 4/4 types PASS (`blk_r2c_stage2` cleared; `8b5d68736470` ancestor of `84423ba4377a`).
**Date:** 2026-12-24

`var e: i32? = nil`, `if val v = e: print v else: ..`, native code: prints 3. Nothing is reported. `run` takes the `else`.

| Absent option of | rc.78 | Stage 2 of cdc0412cf66 | Release source 476aa20ce43 |
|---|---|---|---|
| i8, u8, i16, u16, i32, u32 | enters with 3 | right | enters with 3 |
| u64 | right | right | enters with 3 |
| i64, bool, f32, f64, char, text | right | right | right |

Measured as a local, a parameter, a call result and a record field; on release source with the reproducer below, which fails there for seven
of the eight integer types and passes for i64. A present value, `last()` of an empty array and `o != None` are right.

The binder is cast to its declared type. The result of the cast is a new local without the presence bit of the word, so `!= nil` over a
plain integer was folded to true. The cast now keeps the bit; the word of a `u64?` is a `u64` and needs no cast.

Measured on rc.78 with an absent `i32?`, wrong: `if val` as a statement, with `else`, as an expression, nested, in a lambda, over `o.?`, and through
a type alias; `elif val`; `while val`, which does not stop by itself. Right: `match`, `??`, `unwrap_or`, `is_some`, `is_none`, `== nil`, `?`,
`if val` over `d.get(k)`, over `get`, `last` or `pop` of an array, and over a generic `T?`.

Reproducer: `test/fixtures/compiler/absent_option_binding/main.spl`, eleven lines of output. rc.78 is wrong in all of them, the Stage 2 of
cdc0412cf66 in none. `absent_option_binding_native_spec` runs it for all eight integer types.

## Places (search by name, not by type checker)

- `src/compiler/70.backend/backend/spy_hir_interp_hook_v1.spl` 479 and `95.interp/spy_checked_dispatch_v1.spl` 604 (`failing_lane: u32?`):
  a report names lane 3 where there is none. No other place found in src/compiler, which declares no other such option outside its tests
  except `_byte_lod`, read with `is_none`.
- `src/lib/gc_async_mut/gpu/browser_engine`: `dom_color.spl` 213, 219, 701, 706, `simple_web_html_layout_renderer_foundation_values.spl` 349,
  `style_block_parse.spl` 175 (`u32?`): an invalid colour or alpha is taken as a valid one with value 3.
- `src/lib/gc_async_mut/processing/dataframe_u32_group_count.spl` 78 (`u32?`): a row without a key is counted under key 3.
- `src/lib/nogc_sync_mut/replay/trace_format.spl` 76 (`i32?`).
- `src/app/scv/db/github_provider.spl` 270 and 330 (`u64?`, both start as nil): the first page is compared with 3 and refused with
  GithubSnapshotChangedRetryable. `src/app/scv/db/retention_store.spl` 96 (`day: u64?`). The directory is frozen; it needs a repaired
  compiler, no change.
- Not affected: `row_value_helpers.spl` of the pure SQL database (180 and 239 return `i32?`); its callers use `is_none` and `??`.
