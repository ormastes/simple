# Per-file worker unit: per-module MIR cost scales with the unit's HIR closure

- **Found:** 2026-11-28, manual full-CLI build with the admitted Stage 2 compiler
  (`c7c151462a20…`, source `38cb1016a31`, aarch64 Linux, llvm backend, `--mode dynload`).
- **Status:** open (performance). No source workaround applied.

## Symptom

`SIMPLE_FILE_WORKER_BATCH` larger than the adaptive 16 does not amortise the
per-unit fixed cost; it makes every module slower.

| run | batch | unit HIR closure | `[mir-slow]` for the same module |
|---|---|---|---|
| official `compiler_cli_build` | 16 | 50-70 | `compiler.frontend.core._Ast.decl_nodes` 2.5 s, `lexer_struct` 2.3 s, `hir_lowering.types` 2.9 s |
| manual run1 | 256 | 478 | 17.2 s, 17.6 s, 15.6 s |

In run1 every module, including small ones (`lib.common.binary_inspect`,
`lib.common.base_encoding.utilities`), cost 12-17 s of single-threaded MIR
lowering, flat across the unit (10-module means 12.1, 15.0, 14.4, 13.9, 14.1,
14.0 s). 32 modules took ~570 s (MIR ~450 s + codegen ~100 s); the official
run lowers 16 modules in ~48 s.

The unit's fixed part also grows with the closure: parse+HIR for the
256-claim unit took 16-19 min (closure 478) against ~4 min at closure ~60.

## Measurements of the MIR child (run1, 22 GB RSS, 17.5 GB brk heap)

- ~84,000 minor faults/s, user:system CPU about 1:1.
- `LD_PRELOAD` no-op `malloc_trim` + `MALLOC_TRIM_THRESHOLD_=1GiB` (run2):
  faults fell to ~10,000/s and system time to ~0, but the same modules got
  SLOWER (20-28 s) and the tree peak rose to 42 GB. The trim is not the cause;
  the shim is not a usable workaround and was dropped.

So the cost is user-time work proportional to the loaded closure, done once
per lowered module (candidates, unverified: the consumer-local trait lookup
tables "rebuilt at the start of every lower_module", provider table
relocation/retraction, transient scope promotion).

## Consequence

Throughput of one worker is bounded near 11-12 s/module whatever the batch
(batch 16: ~363 s fixed per unit; batch 256: ~15 s/module), i.e. 13 h+ for the
4,220-module full CLI on one worker. More workers need ~22-25 GB each because
every unit child reloads all 7,194 sources.

## Next step

Enable the MIR section profile (`mir_section_profile_mark`) on one 256-claim
unit and find which section carries the closure-proportional term.

## 2026-12-07: section profile on the in-process lane; dominant term is s3 over setup-filled tables

**Status unchanged: open, needs an owner call (see "Fix options").** No code
change landed; this entry is measurement only.

### Method

- Binary: the admitted Stage 2 compiler
  `build/boot-20261204-1/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
  (sha256 `207ba81d94d1d623…`, 128,159,488 bytes, mtime 2026-12-04 17:42,
  source pin `286f3f83cd89`). The MIR files differ from release/1.0.0
  `0647bcb53ef` mainly in `returned_struct_free_v1.spl`; `transient_owner.spl`
  (+6 lines) and `provider_metadata.spl` (+18) changed only slightly.
- Positional route: `SIMPLE_FILE_WORKERS=0 SIMPLE_MIR_SECTION_PROFILE_FILE=…
  simple native-build <entry>.spl`, under `systemd-run --scope -p MemoryMax=20-24G`,
  one run at a time, private `SIMPLE_CACHE_SCOPE`.
- Entries and closures:
  - `use std.common.base_encoding.{base64_encode}`: closure 7
  - 59 top-level `std.common` modules: closure 182
  - `compiler.frontend.frontend` + `compiler.hir.hir_lowering.types`: closure 513
- NOT measured: the Stage 3 bootstrap capsule lane (`SIMPLE_BOOTSTRAP=1`,
  `SIMPLE_BOOTSTRAP_STAGE3=1`) that produced the 45 s/module figure, and the
  per-file unit lane (`mir_unit_scoped`) from the original report.

### Per-module cost, native

Per-module `p0_start..s5_scope_end` mean:

| closure | modules profiled | mean ms/module |
|---|---|---|
| 7 | 6 | 567 |
| 182 | 181 | 556 |
| 513 | 183 (run stopped at 184 of 513) | 1572 |

The modules differ between runs. For the same 58 modules lowered at both
closure 182 and closure 513:

| section | closure 182 (ms) | closure 513 (ms) | delta (ms) |
|---|---|---|---|
| total | 521 | 1158 | +637 |
| s3_promote_owner | 52 | 302 | +250 |
| p5a_provider_loop | 8 | 151 | +143 |
| s4b_scope_end_only | 176 | 284 | +109 |
| s1_lowered | 169 | 256 | +88 |
| p1_native_traits | 8 | 16 | +8 |
| p5_provider_layouts | 13 | 21 | +8 |

- The slope is about 2 ms per closure module (+637 ms over +331 modules),
  not the 27-30 ms per closure module reported above. On this lane, closure
  513 costs about 1.2-1.6 s per module, against 12-17 s at closure 478. The
  magnitude in this report therefore does not reproduce on the positional
  lane. It must come from the capsule or unit lane, or from the
  swap/concurrency environment noted in the R9 probe.
- s3 and p5a are high from the very first modules at closure 513 and do not
  grow with module order: 255 ms for modules 0-29, 290-420 ms later. The
  cost is closure size at setup, not accumulation.
- An interpreted repro on the seed has providers that each carry a trait and
  an impl, which over-represents traits: the compiler tree has only 45 traits
  and 69 trait impls. It made p1 superlinear (529 ms at P=50, 4987 ms at
  P=200). Natively p1 is 8-16 ms. Do not chase p1 from interpreter numbers.

### s3 attribution (gdb, one module at closure 513)

Method: break on `MirLowering.promote_transient_owner` and time every call to
`promote_and_release_transient_owner_roots`. The call ordinals are mapped to
the pinned source order: 359 calls, with the 3 session roots that the rebuild
flag already guards skipped. The run was not attached to an existing
process. The numbers are from one invocation: the first with the rebuild
flag clear, early in the module loop. s3 that module was 272 ms, including
about 0.05 ms of gdb overhead per call.

| roots | ms |
|---|---|
| `struct_field_hir_type` | 27.2 |
| `struct_field_default_expr` | 25.1 |
| `struct_field_array_elem_type` | 21.0 |
| `symbols` | 17.8 |
| `callable_link_names` | 12.8 |
| all `struct_field_*`, `symbols`, `callable_link_names` and `enum_*` roots | 160.7 |
| the 28 unguarded provider-session-index tables (`provider_method_row_*`, `provider_enum_row_*`, `provider_trait_*row*`, `provider_layout_row_*`, `provider_session_names`, `provider_session_links_ready`, `provider_session_trait_ambiguous_keys`) | 34.5 |

### Root cause (mechanism)

- `rt_transient_heap_promote` (`src/runtime/runtime_native.c:4252`) classifies
  a registered persistent array or dict as traversable and walks every
  child. It does this even when the container was promoted at an earlier
  module boundary and holds no transient child.
- `promote_transient_owner` (`src/compiler/50.mir/_MirLowering/transient_owner.spl:13`)
  promotes about 360 lowering roots at every module boundary.
- Before the module loop, the driver's closure-wide struct prescan fills the
  `struct_field_*` registries for every HIR module
  (`src/compiler/80.driver/driver_pipeline_lowering.spl:1427`, `mir_setup:struct_prescan`,
  `prescan_module_struct_names`), and the enum inventory does the same.
  Every module's s3 therefore re-walks closure-sized tables. This also
  confirms the "consumer-local tables" and "provider table relocation"
  candidates above.
- p5a (+143 ms) is the per-consumer enum-row replay plus the provider loop.
  Which branch the 513 run took (session fast path or per-provider loop)
  was not determined.

### Fix options (owner call)

1. **Guard the 28 session-index tables** under the existing
   `if self.provider_session_needs_promotion:` (`transient_owner.spl:207`).
   - The writers were audited, including alias and indexed stores. Every
     write sits in `ensure_provider_session_v1`,
     `build_provider_layout_index_v1` or `build_provider_trait_impl_index_v1`.
     Nested lowerers only borrow these tables.
   - Saves about 35 ms of s3 per module at closure 513 (about 13% of s3,
     about 3% of the module).
   - Needs `scripts/check/check-mir-transient-scope-boundary.shs` to accept
     a larger guarded set; today it pins exactly three roots.
   - It was implemented and reverted: the gain is small, and it widens a
     memory-safety allowlist that no native run here could exercise.
2. **Skip re-walking unchanged cumulative tables** (`struct_field_*`,
   `symbols`, `callable_link_names`, `enum_*`). This is the dominant share.
   It needs either a dirty or epoch signal at every writer (at least 10 sites
   for `struct_field_default_expr` alone; `rti` already uses this pattern via
   `rti_promote_spare_v1`), or a runtime-level "written in this scope" bit on
   persistent containers.
3. **Bound p5a's per-consumer enum replay** after confirming its branch.

### Other observations

- **RSS climbs during MIR at closure 513:** from 6.3 GiB at module 40 to
  11.0 GiB at module 184, about 34 MiB per module. Retained MIR or a leak:
  undetermined.
- **MIR specs fail on the seed at base:**
  `test/01_unit/compiler/50.mir/function_inventory_scope_retirement_spec.spl`
  fails with `function sffi_env_get not found`. The seed does not resolve the
  aliased re-export `export use …system_env_core.{env_get_nilable as sffi_env_get}`
  in `src/lib/nogc_sync_mut/sffi/system.spl`. A local wrapper made it pass;
  the wrapper was not committed.
- **The boundary checker already fails at base:**
  `check-mir-transient-scope-boundary.shs` reports `FAIL`
  (owner-field-inventory-drift; reverse-abort-helper-invalid;
  unpaired-error-returns=9) on release/1.0.0 `0647bcb53ef`. It is an advisory
  push row.
