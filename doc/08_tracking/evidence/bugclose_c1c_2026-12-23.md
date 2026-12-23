# Evidence: bugclose C1, layout pass and the LLVM route of `compile` (2026-12-23)

Host linux_aarch64. S2A is Stage 2 sha256 `12300caf1aed`, source `eefba6a212f`. The seed is `7822808ad2d7`.
No Stage 2 built from this change exists yet, so both changes are checked by parts, as named below.

## Layout pass (`selfhosted_inprocess_llvm_compile_defines_main_twice_2026-12-23`)

| Check | Result |
|---|---|
| S2A, `plain_main.spl`, `--backend=llvm --layout-optimize` | rc 1, `__simple_main` defined twice |
| S2A, the same with `--coverage` | rc 0, prints `hi` |
| `layout_rebuild_key.spl` built by the seed (`compile --native`) | `into empty 1`, `into copy 2`, `source 2` |
| the same interpreted, and compiled by S2A | 1, 1, 1 |
| `layout_phase_link_order_spec` on the seed interpreter | 20/20; it compares by value and cannot fail on the old code |

`source 2` shows that the copied map shares its storage with the module's map, so the old pass also changed its input.

## `compile --backend=llvm` in process (`stage2_compile_llvm_fails_with_empty_error_2026-12-23`)

S2A takes the new route when `--mcdc-mode=static-off` is added. That option adds no instrumentation.
`plain_main.spl`, `stage2_struct_push.spl` and two probes (default arguments; an enum with a struct payload):
rc 0 and the right output, 4 of 4.

The old route cannot run: on a self-hosted compiler it fails (table in the bug doc), and the seed's `compile` is Rust code
that never enters this dispatcher. The new route is therefore compared with `native-build --backend llvm`:

| `stage2_struct_push.spl` on S2A | rc | Output |
|---|---|---|
| `compile --backend=llvm --mcdc-mode=static-off` (new route) | 0 | `a` |
| `native-build --backend llvm` (run in `bugclose_c1b_2026-12-23.md`) | 0 | `a` |

The two programs' symbols and linked libraries were not compared.

Every option that `compile` knows, on this route (`--backend=llvm`, `llvm-lib`, `llvmlib`). From reading, except where a run is named.

| Option | Result |
|---|---|
| `-o`, `--verbose`, `--low-memory`, `--source`, `--entry-closure`, `--whole-source` | used |
| `--release`, `--debug`, `-g`, `--opt-level`, `--profile`, `--debug-info`, `--debug-trace` | used |
| `--coverage`, `--mcdc`, `--no-mcdc`, `--mcdc-mode`, `--mcdc-owner-bytes`, `--mcdc-global-bytes` | used |
| `--layout-optimize`, `--nogc-strict` | used |
| `--xray`, and `--target` together with it | used, after the checks of `cli_xray_route_error` |
| `--native`, `--emit=elf`, `--emit=native` | harmless: this route builds an executable |
| `--format=native`, `smf`, `self-contained`, `sc`, `both` | passed to the driver; see the runs below |
| `--release-optimized` | `-O3` used; a note says that ThinLTO and x86-64-v3 are not applied |
| `--target` without `--xray` | refused. A triple: use `native-build --target`. Bare metal, SimpleOS, WASM: remove `--backend=llvm` |
| any other `--emit` | refused; `object` names `native-build --emit-object` |
| `--lto`, `--march` | refused; the message names `native-build --lto=thin` or `--cpu=<name>` |
| `--coverage-output` | refused; other routes still ignore it |
| `--pgo-generate`, `--pgo-use` | refused on every route: nothing read them. Removed from the help |
| `--format=<unknown>` | refused; now also on the `--native` route |
| `--backend-plugin`, `--driver-mode`, `--emit-c`, `--emit-vulkan-spirv-assembly` | select another route, or are refused before this one |
| a second source file | ignored, with a message, on every route |

`--format` on S2A with the new route, `plain_main.spl`: `native` rc 0, an executable; `smf` rc 0, an SMF file; `both` rc 0, an
executable, with the SMF in the project cache; `self-contained` was run as `sc`: rc 1, `Runtime binary not found`, because this
checkout has no `bin/simple`.

What changes for a caller:

- Nobody loses a working command: plain `compile --backend=llvm` failed on S2A in every form tried. The old route accepted
  `--lto`, `--march`, `--target` and `--emit` and never passed them on: `aot_native_file_with_backend` sends only the
  backend, `--native`, the level and `--release`.
- `--target` is refused and not passed through, because no cross build on this route was proved. The review of the first version
  found that it gave a host executable with exit code 0.
- `--format=smf` with LLVM now reaches the driver. The closure mode and `--source` reach it too.
- A search of `scripts`, `test`, `src/app`, `examples`, `tools`, `.github`, `doc/07_guide` and `.claude/rules` found no
  LLVM `compile` call with a refused option. `doc/07_guide/infra/testing/coverage.md` shows `--coverage-output` without a backend.
- `SIMPLE_NATIVE_BUILD_TARGET` in the environment is still read by the driver, as on the other routes.
- `src/app/compile/native.spl` keeps its LLVM branch for its own `main`; the compiler it starts now answers in process.

`llvm_compile_in_process_spec` on the seed: 10/10. It checks the function that picks the route, the refusals, and that the
real command returns 1 for each of 11 refused forms. It does not compile a program: in the seed's interpreter the in-process
route stops at an extern that the seed does not have.

Specs that read the changed files, on the seed: `cli_compile_driver_provider_wiring_spec` 3/3, `cli_xray_flag_spec` 5/5,
`cli_nogc_strict_flag_spec` 6/6, `cli_compile_entry_closure_contract_spec` 3/3, `cli_native_build_main_contract_spec` 16/16.
Two fail in one example each, on text of files that this change does not touch: `vulkan_compile_endpoint_source_spec` 1/2
(`driver_aot_codegen_outputs.spl`) and `slim_core_optional_tool_and_backend_plugin_spec` 11/12 (`main_and_help.spl`).

## Compiler maps keyed by a struct (`dict_struct_key_identity_keyed_copied_key_misses_2026-09-13`)

From reading. The only declared struct key is `SymbolId`. A lookup with a copied key misses in a Stage 2. Sites under
`src/compiler/`, apart from the layout pass:

| Sites | Effect |
|---|---|
| `80.driver/driver_hir_pipeline_support.spl:430,433` | `@no_gc(strict)` programs are refused (S2A run: `strict_two_functions.spl`, rc 1) |
| `60.mir_opt/mir_opt/_Inline/driver.spl:345`, `60.mir_opt/mir_opt/mod.spl:833` | inliner and pass results |
| `50.mir/_MirLowering/short_call_contracts.spl:36`, `35.semantics/param_effects/` (`ownership_source_authority.spl:93,202`, `short_param_validation.spl:21`, `infer.spl:672,675`) | ownership and borrow diagnostics |
| `80.driver/driver_collection_planner.spl:102`, `80.driver/cache/collection_archive_analysis_v1.spl:78` | collection plans |
| `enum_semantic_lowering_v1.spl:121,272`, `enum_semantic_declarations_v1.spl:66,78,152,157`, `enum_pattern_totality_v1.spl:142,191` | enum facts |
| `source_union_types_v1.spl:108,120,457` | union types |
| `30.types/type_infer/traits.spl:83`, `25.traits/trait_solver.spl:345` | trait lookup; the solver's tuple key holds a struct, so its cache and cycle check also miss |

Ordinary programs compiled right in every probe (default arguments, enum payloads, unions as parameters, inlining at four levels).

## New rows

`selfhosted_lambda_reading_module_value_segfaults_2026-12-23` (P1) and
`selfhosted_compile_native_c_route_fails_empty_2026-12-23` (P2). The runs are in their bug docs.
