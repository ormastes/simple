# Two top-level functions of one name in one file: the seed calls the first, Stage 2 the last

Status: CLOSED

Record: `doc/08_tracking/bug/db/duplicate_top_level_function_lane_divergence_2026-12-22.sdn`. Status: closed.

## Reproduction

`test/fixtures/repro/rel100_c21f_b/duplicate_function.spl`

| lane | result |
|---|---|
| seed, `run` | `pick=101` (first definition) |
| Stage 2 (sha256 f5572d77, built from efde393263a), LLVM `native-build` | `pick=201` (last definition) |

No lane reports the duplicate.

## Root cause

`src/compiler/10.frontend/_FlatAstBridge/module_assembly.spl` stores top-level
functions in a dictionary keyed by name (`functions[fn_.name] = fn_`, lines
506 and 515). The last definition replaces the
earlier ones before HIR lowering. `function_order` keeps one entry per
definition, so the repeat is still visible there. The seed keeps every
definition; for equal signatures it calls the first, and for different
parameter types it selects by argument type.

## Census (51d7daeb05b)

Text scan of `src/compiler`, `src/app`, `src/lib`: a top-level `fn` name that
occurs twice in one file on the same `@when` path. `@cfg`-selected definitions
are not counted (a parse of such a file keeps one entry per name). Lines inside
triple-quoted text are not counted either: `fn add` at lines 387 and 395 of
`src/compiler/10.frontend/core/interpreter/test_interp.spl` is test input and
must stay.

26 repeated definitions in 15 files:

- 21 with a body identical to the first definition (listed at the end);
- 5 that differ, listed below.

The 10 body-less lines of `src/lib/nogc_async_mut/host_io/stdio.spl` counted
in earlier rows of the record were removed by 8acda56039a.

## The differing pairs

"Differs" means: the seed and the self-hosted compiler run different code for
some call. The Stage 2 behaviour of an overload was measured on a small copy of
the pattern (`ws(i64)` / `ws(text)`, `chk(bool)` / `chk(value)`): the seed
printed `ws_i64=true ws_text=true chk_bool=11 chk_any=20`, Stage 2 printed
`ws_i64=false ws_text=true chk_bool=20 chk_any=20`. The five files themselves
were read, not run.

| file | function | lines | what differs | behaviour differs between the compilers |
|---|---|---|---|---|
| `src/lib/nogc_sync_mut/spec.spl` | `expect` | 1617 / 1622 | `expect(value: bool)` against `expect(value)` | Yes, by reading; std.spec itself was not run on Stage 2, and `expect` is reached by import while the probe was one file. The seed picks by argument type. The self-hosted compiler keeps the untyped one, which calls `fail_assertion("vacuous expect ...")` first, so a bare `expect(true)` records a failure there. |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_foundation.spl` | `_html_is_ascii_ws` | 1826 / 1895 | `(ch: i64)` against `(ch: text)` | Yes. All six callers (lines 1836-1880) pass `s.byte_at(..)`. The self-hosted compiler keeps the text one, so a byte is compared with text and no whitespace is found. The text one has no caller. |
| `src/lib/common/ui/draw_ir.spl` | `draw_ir_command_has_unsupported_v4_state` | 108 / 301 | `fn` against `pub fn`, same body | Not in what runs. The seed keeps the `fn` one and the self-hosted compiler the `pub fn` one; two other modules import the name. Whether `pub` matters for that import was not checked. |
| `src/lib/gc_async_mut/gpu_api.spl` | `gpu_global_id_z` | 78 / 166 | docstring only | No. Both return 0. |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_primitives.spl` | `_isqrt_i64` | 502 / 1216 | local names and type annotations | No. Same Newton iteration. |

None of these is changed by this record's branch.

## Proposed order

1. Decide the two overloads (`selfhosted_top_level_overload_runs_last_definition_2026-12-23`)
   and review the three other differing pairs.
2. Delete the 21 identical repeats listed below,
   after checking that each one is code and not text.
3. Make a repeated top-level function a compile error where both definitions
   are still visible (`module_assembly.spl`, beside the duplicate-method
   check), and the same in the seed.

A HIR warning was tried and withdrawn: a Stage 2 build prints no HIR warning,
it fires on `std.spec` for `expect`, and a recovered diagnostic removes the
directory-aspect fact of a module whose only diagnostic it is.

## The 21 identical repeats

File, first line, repeated line, name (paths under `src/`):

- `app/browser_qual/rendered_theme_and_icon_proof.spl` 248 / 353 `render_browser_theme_showcase_png`
- `app/browser_qual/rendered_theme_and_icon_proof.spl` 252 / 357 `render_browser_theme_showcase_vulkan_png`
- `app/office/file_formats.spl` 181 / 452 `_ff_is_digit`
- `compiler/30.types/simd_capabilities.spl` 23 / 28 `rt_xgetbv`
- `compiler/30.types/simd_capabilities.spl` 79 / 85 `_sffi_xgetbv`
- `compiler/80.driver/cache/cache_types.spl` 100 / 147 `cache_check_result_fresh`
- `compiler/80.driver/cache/cache_types.spl` 103 / 150 `cache_check_result_stale`
- `compiler/80.driver/cache/cache_types.spl` 106 / 153 `cache_check_result_missing`
- `compiler/80.driver/cache/cache_types.spl` 109 / 156 `cache_check_result_error`
- `compiler/80.driver/driver_public_shared.spl` 644 / 659 `_dll_import_library`
- `compiler/90.tools/verify/formal_os_hardware_gate_collectors.spl` 53 / 205 `os_hw_append_unique_hashes_v1`
- `lib/common/processing/tile_ir.spl` 459 / 497 `tile_row_sum_add_f16`
- `lib/common/processing/tile_ir.spl` 462 / 500 `tile_row_sum_normalize`
- `lib/gc_async_mut/gpu_api.spl` 42 / 158 `gpu_local_id_z`
- `lib/gc_async_mut/gpu_api.spl` 66 / 162 `gpu_grid_dim_z`
- `lib/gc_async_mut/oauth/token.spl` 81 / 115 `get_client_credentials_token`
- `lib/gc_async_mut/oauth/token.spl` 92 / 126 `build_client_credentials_request`
- `lib/nogc_async_mut/oauth/token.spl` 81 / 115 `get_client_credentials_token`
- `lib/nogc_async_mut/oauth/token.spl` 92 / 126 `build_client_credentials_request`
- `lib/nogc_sync_mut/oauth/token.spl` 81 / 115 `get_client_credentials_token`
- `lib/nogc_sync_mut/oauth/token.spl` 92 / 126 `build_client_credentials_request`
