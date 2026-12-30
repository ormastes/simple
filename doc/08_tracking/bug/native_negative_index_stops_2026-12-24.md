# Native code stops at a negative index that names an element

**Status:** CLOSED (2026-12-27)

`xs[-1]` is the last element (`doc/07_guide/quick_reference/syntax_quick_reference.md`, "Negative Indexing").
Decision 36, corrected 2026-12-24: an index from `-len` to `-1` reads or stores element `len + i`, on every lane and
for every element type. Below `-len` and from `len` on is the run-time stop.

Native code stops at every negative index, except when it reads a `[u8]`.

## Measured, three elements, linux_aarch64

Native: the compiler source of 3491b636ae0 with the change of review 145, LLVM. Seed: sha256 9d3d41a3469e0258.
Self-hosted interpreter: rc.78. The index is a parameter; `-1` was also written as a constant, with the same result.

| what | index | native | seed interpreter | seed JIT | self-hosted interpreter |
|---|---|---|---|---|---|
| read `[i64]` `[bool]` `[text]` `[Rec]` `[u64]` `[u32]` `[7; 3]` slice | -1, -3 | **stop** | element | element | element |
| the same | -4 | stop | stop | stop | stop |
| read `[f64]` | -1, -3 | **stop** | element | element | element |
| read `[f64]` | -4 | stop | stop | **0.0** | stop |
| read `[u8]` | -1, -3 | element | element | element | element |
| read `[u8]` | -4 | **0** | stop | stop | stop |
| store, all of these types | -1, -3 | **stop** | stored | stored | stored |
| store, all of these types | -4 | stop | stop | stop | stop |
| `s[i]` on a text | -1, -3 | **stop** | char | char | char |
| `s[i]` on a text | -4 | stop | stop | stop | stop |

Bold is wrong. `[u8]` at -4 is `native_u8_array_oob_read_returns_zero_2026-12-23`. The 0.0 of the seed JIT is a defect of
the seed and is not part of this row's repair. Not measured then: compound assignment, nested places and a `mut` argument;
they stopped too, and the fixture holds them now.

```simple
fn at(xs: [i64], i: i64) -> i64: xs[i]
fn main() -> i64:
    print "{at([1, 2, 3], -1)}"    # native: array index out of bounds; wanted: 3
    0
```

## Cause

`emit_bounds_check_for_index` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`) gives the raw index to
`bounds_check`, and that stops below 0. The access after it uses the same raw index.

## Repair, hosted native code (2026-12-24)

A read or store through a runtime getter or setter is now preceded by the MIR intrinsic `index_check`. It lets -len to -1
pass; the getters and setters already count from the end. `bounds_check` stays strict and stays in front of `remove`,
`insert`, an unsigned index (a u64 from 2^63 on only looks negative), GPU code and every access by address.
`index_check` proves neither a later `bounds_check` nor an unchecked byte read (`bounds_check_elim.spl`).

In LLVM the two comparisons and the first branch are those of `bounds_check`; the test for -len to -1 is in the block
behind them. A loop over `[i64]` has the same instructions in range as before. Measured over eight code offsets, because the offset
alone moves a loop by up to 11 %: the best time of each loop over `[i64]`, `[f64]`, `[u8]` and `+=` is the same.
For `s[i]` on a text the pure-Simple `rt_index_get` (`src/runtime/simple_core/core_array.spl`) counts from the end now, as the
C and Rust ones did already. A text read in range costs what it did (8.00 ms before, 7.97 ms after).

Fixture: `test/fixtures/compiler/negative_index/every_place.spl` (23 places, read, store, compound assignment, five
indices), spec `test/01_unit/compiler/mir/negative_index_native_spec.spl`.

## Open

- Freestanding targets keep the stop: there the runtime of arm32 refuses a negative index itself, and `src/os` is frozen.
- `[u8]` at -len-1 reads 0 (decision 36, `native_u8_array_oob_read_returns_zero_2026-12-23`).

## Code that relied on the stop at -1

An index of -1 for "not found" stopped in native code and reads the last element now, as in the interpreters. Searched in
`src/compiler` and `src/lib`: an index that comes from a function returning -1 (nested in the brackets, or through a
local without a visible sign test); each place read. A place that leaves the sign test to a called function can be
missing from this list.

A miss could occur here, and is repaired:

- `src/lib/nogc_async_mut/engine/physics/world2d.spl` and `world3d.spl`: `node_to_body` and `node_to_collider` hold -1 for a
  node without a body or collider, and the accessors used the word without a test. For such a node the interpreters read or
  moved the LAST body already. `body_of` and `collider_of` stop now and name the node; spec `node_without_body_spec.spl`.
  `set_body_position` and `set_body_rotation_quat` (3D) ignore such a node, as before.

A miss cannot occur, because the same function has checked the key before or the key comes from the searched list:
`macro_reference_projector.spl`, `public_summary_projector.spl`, `demand_mir_evidence_builder.spl`,
`execution_domain_affinity_lease_v1.spl`, `libver/prebuilt.spl`, `scv/db_schema_migration_v2.spl`, `scv/build_capture_v1.spl`,
`module_surface_registry.spl`, `module_import_resolution.spl`, `assurance/proof_dag.spl`, `exec_mapping_cleanup_v1.spl`,
`aspect_dynload_lifecycle_v1.spl`, `aspect_pack.spl`, `x25519_mlkem768/measurement_qualification.spl`, `image/dng.spl`,
`cid_config_runtime_v1.spl`, `lifecycle_kernel.spl`, `browsing_context.spl`, `gui_content_renderer.spl`, `oci_runtime_v1.spl`,
`docker_runtime_v1.spl`, `simple_container_adapter_v2.spl`, `pixel_store.spl`, `binding_runtime_v1.spl`,
`provider_generation_v2.spl`, `structural_mask_leases_v1.spl`.

`src/app` (searched 2026-12-24, after a review found two places there): an index that comes from a search, also nested in the
brackets, and `xs[i - 1]` without a visible test of `i` in the same function. Again a pattern search and reading, no proof.
In no place outside the frozen directories can -1 arrive:

- `ui.chromium.devtools/css_inspector.spl` `block_for`: called only through `selected_block`, from `selected_lines`, after
  `has_selection`. An id is selected only while it has a block, and `clear`, which alone drops blocks, clears the selection.
- `svim/_SvimCore/session_operators.spl` `_restore_snapshot`: `active_buffer_index()` is -1 whenever `active_window_index()`
  is, and that is tested first.
- `simple_lab/lab_debug.spl` (11 operations by session id): each route of `lab_server.spl` refuses a session without a lane
  first (`_lab_debug_guard`).
- `notebook/.../session_manager.spl`, `build/scheduler/planner.spl`, `play/wm_remote_app_host.spl`, `evidence_manifest.spl`,
  `layout_geometry_diff.spl`, `pixel_grid.spl`: the key was found or tested before, or comes from the searched list.
- Percentiles (`n2_feedback_evidence_v1.spl`, `n2_latency_numeric.spl`, `matched_perf.spl`): called with 50, 95 and 99 only, so
  the rank is at least 1. The other `- 1` places take a line number or a count that starts at 1.
- `sorted[-1]` and `xs[xs.len() - 1]` on an empty array stop as before.

Frozen, not changed: `browser/service/broker.spl:785` (`dispatch_action`) reads `self.leases[lidx]` without a test, where other
methods of the class test `lidx >= 0`. Not shown whether a valid grant can exist without a lease; if so, the action is judged by
the last lease of another tab. `office/sheets/pivot.spl:208` looks a row key up in the list built from the same rows.
