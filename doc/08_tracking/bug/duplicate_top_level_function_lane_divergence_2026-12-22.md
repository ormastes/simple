# Two top-level functions of one name in one file: the seed calls the first, Stage 2 the last

Record: `doc/08_tracking/bug/db/duplicate_top_level_function_lane_divergence_2026-12-22.sdn`. Status: open.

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

## Census (b4cd8d73fcb)

Text scan of `src/compiler`, `src/app`, `src/lib`: a top-level `fn` name that
occurs twice in one file on the same `@when` path. `@cfg`-selected definitions
are not counted (a parse of such a file keeps one entry per name).

38 repeated definitions in 17 files:

- 23 with a body identical to the first definition;
- 10 body-less lines in `src/lib/nogc_async_mut/host_io/stdio.spl` (lines
  110-119 repeat 45-102), tracked as `host_io_stdio_module_unusable_2026-12-22`;
- 5 that differ, listed below.

## The differing pairs

"Differs" means: the seed and the self-hosted compiler run different code for
some call. The Stage 2 behaviour of an overload was measured on a small copy of
the pattern (`ws(i64)` / `ws(text)`, `chk(bool)` / `chk(value)`): the seed
printed `ws_i64=true ws_text=true chk_bool=11 chk_any=20`, Stage 2 printed
`ws_i64=false ws_text=true chk_bool=20 chk_any=20`. The five files themselves
were read, not run.

| file | function | lines | what differs | behaviour differs between the compilers |
|---|---|---|---|---|
| `src/lib/nogc_sync_mut/spec.spl` | `expect` | 1615 / 1620 | `expect(value: bool)` against `expect(value)` | Yes, by reading; std.spec itself was not run on Stage 2, and `expect` is reached by import while the probe was one file. The seed picks by argument type. The self-hosted compiler keeps the untyped one, which calls `fail_assertion("vacuous expect ...")` first, so a bare `expect(true)` records a failure there. |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_foundation.spl` | `_html_is_ascii_ws` | 1826 / 1895 | `(ch: i64)` against `(ch: text)` | Yes. All six callers (lines 1836-1880) pass `s.byte_at(..)`. The self-hosted compiler keeps the text one, so a byte is compared with text and no whitespace is found. The text one has no caller. |
| `src/lib/common/ui/draw_ir.spl` | `draw_ir_command_has_unsupported_v4_state` | 108 / 301 | `fn` against `pub fn`, same body | Not in what runs. The seed keeps the `fn` one and the self-hosted compiler the `pub fn` one; two other modules import the name. Whether `pub` matters for that import was not checked. |
| `src/lib/gc_async_mut/gpu_api.spl` | `gpu_global_id_z` | 78 / 166 | docstring only | No. Both return 0. |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_primitives.spl` | `_isqrt_i64` | 502 / 1216 | local names and type annotations | No. Same Newton iteration. |

None of these is changed by this record's branch.

## Proposed order

1. Decide the two overloads (`selfhosted_top_level_overload_runs_last_definition_2026-12-23`)
   and review the three other differing pairs.
2. Delete the 23 identical repeats and the body-less `stdio.spl` lines.
3. Make a repeated top-level function a compile error where both definitions
   are still visible (`module_assembly.spl`, beside the duplicate-method
   check), and the same in the seed.

A HIR warning was tried and withdrawn: a Stage 2 build prints no HIR warning,
it fires on `std.spec` for `expect`, and a recovered diagnostic removes the
directory-aspect fact of a module whose only diagnostic it is.
