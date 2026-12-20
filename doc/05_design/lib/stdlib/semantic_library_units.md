# Semantic Library Units for `src/lib`

**Status:** design proposal (analysis only; no manifest or code is changed here). 2026-12-07.
**Owner directive (2026-12-07):** "lib should semantically divided, not only just 6gb".
**Measured at:** release/1.0.0 `7b94b2a478b`.
**Builds on:** `doc/05_design/compiler/incremental_build/library_unit_build_and_link.md`
(unit model, `iface.sdn`, link set). This file lives under `doc/05_design/lib/stdlib/`
because `compiler/incremental_build/` already holds 12 files (limit 10).

Today `src/lib/simple.sdn` declares all of `src/lib` as ONE `type: library` unit,
`simple-std`: 10,362 `.spl` files. This design divides it into **54 semantic units**
(by domain meaning, not by memory tier), each with its own manifest and declared
dependencies, so each can be built separately (archive or dynlib). Fitting the
6 GB whole-build budget is a consequence of the split plus two compiler changes
(§5); the split alone does not deliver it. Today 51 of the 54 sit in one cycle
through 549 import lines (§3); the DAG exists only after stage 1.

## 1. What was measured

Import graph of `src/lib`, from every `use` / `import` / `export use` / `pub use`
line (27,597 lines), resolved to files: `std.` / `lib.` prefix stripped,
`src/lib/<path>` first, then the tiers; longest file match
(`X.spl`, `X/__init__.spl`, `X/mod.spl`); relative and sibling imports resolved
against the importer. Tools: `grep` + `awk` only.

**Correction (2026-12-10, Stage 0 review).** That reading missed four line
forms the parser also turns into a `decl_use_import`, and its search order is
not the compiler's. The Stage 0 checker reads them all and follows
`resolution.spl` `resolve()`:

- forms: `use lazy M`; `from M import {..}`; `export A, B from M`,
  `export * from M`, `export {..} from M` (and a closing `} from M`),
  `export M.{..}` (a dotless `M` of an export form is a sibling,
  `parser_decls_use.spl`); `mod X` / `pub mod X`, the child `.X`
  (`_ParserDecls/enum_module_body.spl`). `export M.*` is an export list, not an
  import;
- order: the importer's directory first, then `src/lib`, then the tiers in
  `TIER_PRECEDENCE` (`resolution.spl:715`: nogc_async_mut, nogc_sync_mut,
  nogc_async_immut, common, gc_async_mut, nogc_async_mut_noalloc);
  `X/__init__.spl` before `X.spl`; no `X/mod.spl` candidate (the resolver has
  none).

At `7b94b2a478b` this gives 28,043 import lines, **572** back edges (not 549)
and **348** upward imports (not 347). The tables of §2-§4 keep the 549-edge
measurement; Stage 1 works from the checker's baseline.

| Fact | Value |
|---|---|
| `.spl` files | 10,362 |
| resolved file-to-file import edges | 26,957 |
| unresolved import lines (docstring text, stale names) | 133 (0.5%) |
| imports of `app.*` / `compiler.*` from inside `src/lib` (upward) | 347 lines in 181 files |
| pure re-export facade files (only `use` / `export use` lines) | 2,732 (26%) |
| tier-less `std.X` imports that exist under 2+ tiers | 3,088 (11%) |
| file-level import cycles (SCCs) | 50, covering 146 files; largest 17 (`scv/store` group), 11 (`nogc_sync_mut/js/engine/interpreter*`) |

Three findings shape the partition:

1. **The file graph is almost acyclic.** 50 small cycles, 146 files. A DAG of
   units is reachable; every large cycle below is an artifact of grouping.
2. **Tiers are not layers.** `nogc_async_mut -> nogc_sync_mut` has 1,649 file
   edges and the reverse direction 494; `common -> nogc_sync_mut` has 43;
   `gc_sync_mut` is 859 facades over `gc_async_mut`. Grouping by tier x domain
   gives 687 candidates with one 178-candidate cycle. Splitting the proposed
   units by tier again (237 unit x tier pieces) still leaves one 126-piece
   cycle. So a unit is a **domain across tiers**, not a tier slice.
3. **The tier search order is not one order.** `TIER_PRECEDENCE`
   (`resolution.spl:716`: common, noalloc, sync, async, gc_async),
   `driver_entry_closure_core.spl:1949`, `module_surface_registry_index.spl:387`
   and the seed (`interpreter_module/path_resolution.rs:481` `VARIANTS` and
   `:1005`, the latter in the same order as the registry index) list the tiers in four different
   orders. Resolving with the first or the second of these changes the target
   FILE of 1,989 edges, but the unit-pair, cross-unit-edge and back-edge
   counts of §3 are identical, because same-named modules of different tiers
   land in the same domain unit.

## 2. The partition

54 units, named `std-<unit>`. Columns: **L** = level (longest dependency path;
units of one level build concurrently); **files** = `.spl` count; **code** =
files that are not pure facades; **ext** = distinct modules of other units
imported directly (a lower bound on the interfaces a unit compile must read:
a facade pulls its backing module, and signature types pull more); **closure** =
modules in the unit's transitive import closure inside `src/lib` (what a unit
compile holds today, without interface-only reading); **back** = import edges
that point against the order (§3). The last column lists the largest source
domains with file counts; a domain name means that directory under every tier
that has it (`common/`, `nogc_sync_mut/`, `nogc_async_mut/`, `gc_async_mut/`,
`gc_sync_mut/`, ...).

| L | unit | files | code | ext | closure | back | main domains (files) |
|---|---|---|---|---|---|---|---|
| 0 | `std-core` | 424 | 257 | 52 | 617 | 82 | src 95, <tier>/*.spl 91, ptr 28, buffer 19, <root>/*.spl 18, math 16, persistent_map 16, persistent_sorted_map 12, +29 more |
| 1 | `std-encoding` | 134 | 123 | 16 | 229 | 14 | encoding 35, structural/parse 25, sdn 17, json 13, <tier>/*.spl 9, markdown 8, cbor 6, yaml 5, +7 more |
| 2 | `std-rt-base` | 301 | 232 | 42 | 436 | 41 | sffi 103, <tier>/*.spl 80, simd 41, ffi 24, unsafe 17, rt_hal 15, sffi/ (root) 7, memory 4, +4 more |
| 3 | `std-crypto` | 102 | 93 | 19 | 145 | 7 | crypto 64, jwt 9, crypto/ (root) 9, aes 8, bcrypt 7, crypto_accel 3, cert 2 |
| 4 | `std-structural` | 176 | 148 | 37 | 305 | 33 | structural 107, composition 50, mdsocpp/ (root) 6, svmg 5, compiler_artifact_service/ (root) 3, compiler/ (root) 3, hir 1, spm 1 |
| 4 | `std-traceability` | 89 | 85 | 9 | 103 | 0 | traceability 89 |
| 5 | `std-orch-contracts` | 226 | 224 | 24 | 273 | 15 | contracts/container 80, contracts/orchestration 63, contracts/mux 21, contracts/execution 18, build_manager 17, contracts/* 11, contracts/provider_cli 5, contracts/security 5, +2 more |
| 6 | `std-async` | 142 | 117 | 29 | 281 | 12 | <tier>/*.spl 27, async 26, kernel_plugin 23, concurrent 23, async_host 22, actor 5, async_ring 5, actor_snapshot 4, +4 more |
| 7 | `std-net` | 177 | 86 | 30 | 318 | 23 | tls 43, net 37, tcp 37, websocket 26, dns 16, quic 4, bgp 4, dtls 4, +2 more |
| 8 | `std-io-sffi` | 398 | 287 | 99 | 648 | 66 | io 390, <tier>/*.spl 8 |
| 9 | `std-io-fs` | 279 | 218 | 78 | 434 | 24 | <tier>/*.spl 49, fs_driver 48, platform 34, fs 28, env 22, file_system 21, shell 17, process 13, +15 more |
| 10 | `std-spec` | 239 | 181 | 59 | 432 | 17 | spec 94, src 53, mcdc 14, testing 12, test 12, examples 11, spipe 10, <tier>/*.spl 9, +8 more |
| 9 | `std-compress` | 139 | 91 | 20 | 241 | 8 | compression 78, compress 49, archive 8, <tier>/*.spl 4 |
| 11 | `std-ml` | 220 | 159 | 15 | 340 | 0 | pure 56, src 52, torch 39, linalg 19, science_math 18, scipy/ (root) 17, ndarray 9, pure/ (root) 6, +1 more |
| 10 | `std-sosix` | 88 | 82 | 86 | 747 | 26 | sosix 75, contracts/sosix 12, posix 1 |
| 9 | `std-messaging` | 121 | 77 | 7 | 139 | 0 | kafka 28, mqtt 28, smtp 27, stomp 24, redis 9, imap 5 |
| 10 | `std-security` | 124 | 79 | 37 | 300 | 2 | security 110, privilege 9, sbom 2, provenance 1, redaction 1, trust 1 |
| 12 | `std-database-store` | 282 | 147 | 47 | 458 | 9 | db 118, storage 57, search 33, cache 21, storage_roots 15, simple_db_if 12, df 12, web_db_offload 8, +1 more |
| 13 | `std-database-sql` | 187 | 122 | 66 | 427 | 5 | database 187 |
| 14 | `std-host-adapters` | 160 | 156 | 124 | 576 | 26 | io (host adapters) 160 |
| 11 | `std-debug` | 304 | 277 | 36 | 454 | 28 | debug 303, <tier>/*.spl 1 |
| 12 | `std-baremetal` | 166 | 148 | 19 | 279 | 5 | baremetal 125, driver 20, qemu 15, hal 6 |
| 15 | `std-exec` | 80 | 69 | 27 | 208 | 4 | jit 35, runtime 10, exec_contract 7, execution 7, linker 5, plugin 5, link_working_set 5, script_cache 4, +2 more |
| 13 | `std-hardware-rtl` | 250 | 232 | 10 | 349 | 0 | hardware/ (root) 204, hardware 44, isa 2 |
| 16 | `std-diagnostics` | 275 | 203 | 62 | 480 | 1 | sanitizer 72, trace 48, dap 38, benchmark 33, <tier>/*.spl 19, failsafe 16, diagnostics 13, mem_tracker 13, +6 more |
| 17 | `std-container` | 194 | 187 | 191 | 764 | 3 | container 179, container_policy 8, oci 5, container_session 2 |
| 11 | `std-ui-model` | 208 | 200 | 35 | 272 | 12 | ui 208 |
| 12 | `std-tooling` | 138 | 93 | 30 | 270 | 0 | cli 38, src 30, tooling 18, lint_kernel 11, cli_output 11, tooling_kernel/ (root) 10, app_interface 5, build_progress 4, +5 more |
| 10 | `std-appfw` | 36 | 7 | 6 | 116 | 0 | src 36 |
| 10 | `std-media` | 38 | 33 | 17 | 99 | 1 | image 15, media 10, audio 6, video 3, animation 2, imaging 2 |
| 17 | `std-ui-toolkit` | 246 | 147 | 141 | 821 | 47 | ui 45, tui 40, web_ui 40, common/engine 27, ui_test 26, text_layout 18, drawing 14, render_scene 13, +5 more |
| 18 | `std-ui-shell` | 158 | 106 | 30 | 300 | 0 | terminal 60, tiny 31, compositor 27, desktop 24, tmux 5, wm 5, window_protocol 4, display_protocol 2 |
| 15 | `std-package` | 162 | 125 | 45 | 373 | 0 | package 126, task_runner 24, dependency_tracker 12 |
| 15 | `std-http` | 316 | 224 | 114 | 924 | 1 | http 120, http_server 73, web_framework 58, http_client 32, <tier>/*.spl 26, hpack 7 |
| 16 | `std-auth` | 46 | 36 | 15 | 187 | 0 | oauth 28, oidc 8, saml 5, ldap 5 |
| 14 | `std-scv` | 187 | 187 | 49 | 366 | 0 | scv/ (root) 187 |
| 17 | `std-test-runner` | 284 | 103 | 101 | 648 | 4 | test_runner 284 |
| 18 | `std-test-replay` | 272 | 90 | 24 | 397 | 0 | replay 208, play 64 |
| 18 | `std-gpu` | 273 | 217 | 111 | 802 | 15 | gpu 96, slang 80, renderdoc 23, compute 16, gpu_lane 14, cuda 12, gpu_driver 12, <tier>/*.spl 11, +2 more |
| 19 | `std-render2d` | 245 | 188 | 94 | 673 | 10 | gpu/engine2d 245 |
| 20 | `std-processing` | 131 | 131 | 49 | 403 | 0 | processing 131 |
| 21 | `std-web` | 382 | 334 | 136 | 903 | 1 | gpu/browser_engine 219, js 109, web 38, js/ (root) 10, script_host 3, browser 1, lua 1, web/ (root) 1 |
| 22 | `std-skia` | 190 | 171 | 52 | 621 | 0 | skia/ (root) 117, blink/ (root) 42, viz/ (root) 12, cc/ (root) 9, gui/ (root) 8, content/ (root) 2 |
| 18 | `std-engine-physics` | 152 | 77 | 7 | 160 | 0 | engine/physics 152 |
| 20 | `std-engine-render` | 156 | 77 | 22 | 291 | 4 | engine/render 99, engine/animation 21, engine/scene 21, engine/sprite 15 |
| 21 | `std-engine-core` | 208 | 87 | 35 | 416 | 1 | engine/audio 38, engine/core 33, engine/component 29, engine/resource 23, engine/llm 21, engine/net 15, engine/input 12, engine/build 9, +5 more |
| 21 | `std-render3d` | 129 | 55 | 11 | 282 | 0 | gpu/engine3d 129 |
| 22 | `std-game` | 173 | 108 | 42 | 576 | 0 | game2d 97, game_net 28, ecs 18, game3d 10, game 8, sfm 7, steam 5 |
| 19 | `std-mcp` | 326 | 211 | 85 | 1011 | 2 | mcp 148, mcp_sdk 67, llm 38, hooks 32, daemon_sdk 24, llm_diagnostics 17 |
| 20 | `std-orchestration` | 147 | 131 | 189 | 809 | 0 | orchestration 115, service 28, workspace_policy 4 |
| 23 | `std-editor` | 172 | 165 | 50 | 662 | 0 | editor/ (root) 136, editor 36 |
| 24 | `std-lsp` | 117 | 96 | 55 | 296 | 0 | lsp 102, notebook 15 |
| 16 | `std-enterprise` | 106 | 64 | 9 | 258 | 0 | payment 26, enterprise_store 6, enterprise_sale 5, enterprise_session 4, enterprise_finance 4, enterprise_booking 3, enterprise_channel 3, enterprise_hcm 3, +24 more |
| 18 | `std-wine` | 87 | 87 | 6 | 99 | 0 | <tier>/*.spl 87 |
| - | `std-sosix-base` | 12 | - | - | - | - | sosix leaves imported from below host-adapters (time, entropy, fs_v1, secure_temp_dir, ...), database/atomic 2, io/windows_process_text, container_policy/darwin_sandbox_policy_v1 (Stage 1 round 3; L and cost columns not re-measured) |
| - | `std-net-io` | 48 | - | - | - | - | net (socket wrappers, 4 tiers), net_server, dns: the socket-level API over io-sffi (Stage 1 round 3, D0; L and cost columns not re-measured) |

Totals: 10,362 files, 7,630 non-facade. Longest chain: 25 levels (L0-L24).
Rows are in dependency order; an import from a unit to a unit in a later row
is a **back edge**. The complete assignment of files to units is Appendix A.

Grouping notes:

- `std-core` holds the tier-root value/collection modules (`text`, `option`,
  `result`, `array`, `math`, persistent collections, `ptr`, `buffer`).
  Tier-root files were assigned by name (`mimalloc*`, `allocator`, `gc`, `rc`,
  `atomic`, `simd*`, `intrinsics` -> `rt-base`; `async*`, `actor_*`, `gen_*`,
  `thread_*`, `mailbox*` -> `async`; `wine_*`, `proton*` -> `wine`; ...). That
  name rule is a heuristic and must be reviewed file by file in stage 1.
- `nogc_sync_mut/io/` is two things: the host SFFI surface (`std-io-sffi`) and
  ~160 container/orchestration host adapters (`linux_*`, `windows_*`,
  `darwin_*`, `host_*`, `group_*`, `machine_*`, `retained_*`, ...), which import
  `contracts/container`, `build_manager` and `sosix`. The adapters are
  `std-host-adapters`; leaving them in io puts io above orchestration.
- `gc_async_mut/gpu/` is split: `engine2d` -> `render2d`, `engine3d` ->
  `render3d`, `browser_engine` -> `web`, the rest -> `gpu`.
- `common/contracts/*` is `std-orch-contracts` (with `build_manager`), except
  `contracts/sosix` -> `sosix`. `common/engine` (geometry, colour, interaction)
  goes to `ui-toolkit`; `structural/parse` goes to `encoding` (SDN uses it).
- `<tier>/src/` is a mirror directory, not a domain (183 of its 266 files are
  facades). It is split by sub-domain: `src/testing` -> `spec`, collections,
  core and math -> `core`, `dl` / `tensor` / `exp` -> `ml`, `src/tooling` ->
  `tooling`; only aop, di, decorators, context manager and config stay in
  `std-appfw` (36 files).
- First-pass units `test`, `engine`, `io`, `ui`, `debug`, `devtools`,
  `database`, `structural`, `hardware`, `http` were 362-742 files and were
  split along existing sub-domains. `browser_engine` and `js` were tried as
  two units and merged back: 45 edges one way, 55 the other.

### Size against the 6 GB budget

The MIR admission price is `clamp(16,015 kB x closure modules, 9.0 GB, 26.4 GB)`
(`src/app/cli/shard_mem_clamp.spl`); the coordinator peak was 557 MB. At
16,015 kB per module, (6,000,000 - 557,276 kB coordinator) / 16,015 is about
**339 modules** in one worker (358 at `MemoryMax=6G` = 6 GiB); 300 is
the soft cap used here.

- Over 300 files: `core` 424 (257 code), `io-sffi` 398 (287), `web` 382 (334),
  `mcp` 326 (211), `http` 316 (224), `debug` 304 (277), `rt-base` 301 (232).
  Only `web` exceeds 300 non-facade modules; it stays one unit because the JS
  engine, the DOM/layout engine and the web API glue import each other in both
  directions. `io-sffi` is over because each tier re-exports the same SFFI
  surface (111 facades).
- Whether a facade costs the same as a code module is not measured; the price
  formula does not distinguish them. Stage acceptance measures RSS, it does
  not rely on the price.
- **Without interface-only reading**, a unit compile holds its closure:
  99 (`wine`, `media`) to 1,011 (`mcp`) modules, against 4,275 for the full
  CLI. 24 of the 54 units have a closure of 339 modules or less.
- **With interface-only reading**, a unit compile holds its own modules plus
  at least the interfaces of its `ext` modules (6 to 191).

## 3. Cycles, and the edges that break them

Units must form a DAG (`library_unit_plan_v1` returns `Err` on a cycle).
With the order of §2:

| Measure | Value |
|---|---|
| unit pairs with at least one import | 606 |
| cross-unit file edges | 9,888 |
| edges against the order (**back edges**) | 549 import lines (5.6%), 536 distinct file pairs, in 127 unit pairs |
| files holding a back edge / files targeted | 343 / 313 |
| file-level cycles that span two units | 3 (2, 4 and 7 files, all `io-sffi` / `io-fs` / `host-adapters` / `rt-base`) |

Without those 549 edges the 54 units are a DAG. With them, 51 of the 54
sit in one cycle. Re-homing single files (move a file to the unit of its
importers or imports when that removes back edges) gives the cost of fixing it:

| Files re-homed | Back edges (of 536 file pairs) left to cut by hand |
|---|---|
| 50 (each removes 3 or more) | 308 |
| 112 (each removes 2 or more) | 196 |
| 296 (each removes 1 or more) | 47 |

Worst unit pairs (back edges / edges in the allowed direction), with one site:

| Pair (importer -> imported) | back / fwd | Example |
|---|---|---|
| `io-sffi -> io-fs` | 29 / 105 | `nogc_sync_mut/io/process_input_control_v1.spl:4` -> `common/process/input_control_v1` |
| `core -> rt-base` | 24 / 31 | `src/lib/std_archive_root.spl:15` -> `io_runtime` |
| `sosix -> host-adapters` | 21 / 21 | `nogc_sync_mut/sosix/windows_memory_v1.spl:2` -> `nogc_sync_mut/io/windows_process_owner` |
| `ui-toolkit -> render2d` | 18 / 37 | `gc_async_mut/ui/android_vulkan_host.spl:44` -> `gpu/engine2d/android_vulkan_surface` |
| `net -> io-sffi` | 16 / 21 | `gc_async_mut/net/tcp.spl:34` -> `nogc_sync_mut/io/tcp` |
| `io-sffi -> host-adapters` | 16 / 118 | `nogc_sync_mut/io/dir_entry_ops.spl:20` -> `io/linux_helper_root_v1` |
| `core -> encoding` | 18 / 14 | `gc_async_mut/buffer/utilities.spl:4` -> `common/encoding/utf8` |
| `ui-toolkit -> web` | 14 / 61 | `gc_async_mut/ui/web_render_engine2d_surface.spl:19` -> `gpu/browser_engine/simple_web_renderer` |
| `structural -> gpu` | 13 / 25 | `common/structural/execution/profile_codec.spl:37` -> `common/compute/placement_contracts/semantic` |
| `rt-base -> io-sffi` | 12 / 63 | `nogc_sync_mut/mem/dump.spl:12` -> `nogc_sync_mut/io_runtime` |
| `orch-contracts -> debug` | 12 / 0 | `common/contracts/mux/wire_budget_03_v1.spl:4` -> `common/debug/capability` |
| `core -> crypto` | 12 / 13 | `src/lib/crypto.spl:12` -> `crypto/types` |
| `structural -> async` | 11 / 12 | `nogc_sync_mut/composition/environment_variants/native_callable_owner_v1.spl:8` -> `concurrent/mutex` |
| `debug -> exec` | 11 / 18 | `nogc_sync_mut/debug/remote/exec/adapter_ch32v307.spl:15` -> `jit/jit_util` |
| `debug -> diagnostics` | 11 / 33 | `nogc_sync_mut/debug/formats/test/lldb_dap_spec.spl:10` -> `dap/adapter/lldb_dap` |
| `rt-base -> async` | 10 / 8 | `gc_async_mut/mimalloc_tls.spl:12` -> `nogc_async_mut/thread_sffi` |

Several pairs are close to balanced (`sosix`/`host-adapters` 21/21,
`core`/`encoding` 18/14, `core`/`crypto` 12/13, `rt-base`/`async` 10/8): there
the direction is a choice, and the fix is to move the shared files, not to
flip the order.

Files that many back edges point at — moving one of these down removes several
edges at once:

| Target file (current unit) | back edges in | Importing units |
|---|---|---|
| `nogc_sync_mut/fs/host_path` (`io-fs`) | 15 | `io-sffi`, `rt-base` |
| `common/debug/capability` (`debug`) | 12 | `orch-contracts` (`contracts/mux`) |
| `src/lib/io_runtime.spl` (`rt-base`) | 11 | `core`, `encoding` |
| `common/media/core` (`media`) | 7 | `compress` |
| `nogc_sync_mut/runtime/thread_local` (`exec`) | 7 | `rt-base`, `io-sffi`, `spec` |
| `nogc_sync_mut/io/tcp` (`io-sffi`) | 6 | `net` |
| `nogc_sync_mut/io/windows_process_owner_abi` (`host-adapters`) | 6 | `sosix`, `io-sffi`, `rt-base` |
| `common/compute/placement_contracts/semantic` (`gpu`) | 6 | `structural` |
| `nogc_sync_mut/jit/jit_util` (`exec`) | 6 | `debug` |
| `common/crypto/sha256` (`crypto`) | 6 | `rt-base`, `core`, `encoding` |

The full list (549 rows of `importer.spl:line -> imported`) is attached to the
pull request that adds this document, and is reproducible from §1 and
Appendix A; stage 0 commits it as a baseline file next to its checker.

### Upward imports: `src/lib` importing `app` and `compiler`

`simple-app` and `simple-compiler` depend on `simple-std`. 347 import lines in
181 lib files name `app.*` or `compiler.*`. Six of them are
`use compiler.mir_opt.*` inside `src/lib/compiler/mir_opt/` and may resolve
inside lib; the rest go upward. A unit holding such a file cannot be built
below the compiler or the app.

| Unit | Lines | Example |
|---|---|---|
| `debug` | 114 | `nogc_sync_mut/debug/remote/backend_generic.spl:7` `use app.debug.remote.target.target_info` |
| `scv` | 79 | `scv/commit_policy.spl:9` `use app.io.mod`; `scv/hir_fingerprint.spl:26` `use compiler.common.api_surface_contract` |
| `lsp` | 52 | `gc_async_mut/lsp/server.spl:4` `use compiler.treesitter` |
| `diagnostics` | 23 | `nogc_sync_mut/dap/server.spl:9` `use app.dap.hooks` |
| `test-runner` | 22 | `nogc_sync_mut/test_runner/test_runner_args.spl:28` `use compiler.common.assurance.policy_names` |
| `gpu` | 13 | `gc_async_mut/gpu_lane/cuda_jit_lane_executor.spl:39` `use compiler.common.config` |
| `structural` | 7 | 6 are the `src/lib/compiler/mir_opt/` lines above |
| `mcp` | 6 | `nogc_async_mut/mcp/debug_log_tools.spl:12` `use compiler.frontend.core.aop_debug_log` |
| `tooling` | 5 | `nogc_sync_mut/cli_output/log_writer.spl:6` `use app.io.file_ops` |
| 10 other units | 26 | `security` 4, `database-store` 4 (`common/search`), `editor` 4, `spec` 3, six units with 1-2 |

The units either move out of `src/lib` to sit beside their app, or the imported
pieces move down into a std unit. That is an owner decision (§7).

## 4. Declared dependencies

Direct dependencies of each unit after the back edges are removed. These are
the `project.dependencies` of each manifest. They follow measured imports, and
re-homing in stage 1 changes the counts and levels of §2. The listed
inversions (`gpu` -> `test-runner` / `http`, `lsp` -> `skia` / `gpu` / `editor`,
`editor` -> `game`, `database-store` -> `ml`, `ml` -> `spec`, `tooling` /
`package` -> `ui-model`, `exec` -> `baremetal` / `host-adapters`) are to be cut
in stage 1, not kept. *Status 2026-12-10* (generated manifests): `gpu` ->
`test-runner`, `lsp` -> `skia` and `lsp` -> `gpu` are gone after the file
re-homing. The other nine are still measured imports, so the manifests declare
them until those imports are cut.

| unit | depends on (`std-` omitted) |
|---|---|
| `std-core` | - |
| `std-encoding` | core |
| `std-rt-base` | core, encoding |
| `std-crypto` | core, encoding, rt-base |
| `std-structural` | core, crypto, encoding, rt-base |
| `std-traceability` | core, crypto, encoding |
| `std-orch-contracts` | core, crypto, encoding, structural |
| `std-async` | core, crypto, orch-contracts, rt-base, structural |
| `std-net` | async, core, crypto, encoding, rt-base |
| `std-io-sffi` | async, core, crypto, encoding, net, orch-contracts, rt-base, structural |
| `std-io-fs` | async, core, crypto, encoding, io-sffi, orch-contracts, rt-base, structural |
| `std-spec` | async, core, crypto, encoding, io-fs, io-sffi, rt-base, traceability |
| `std-compress` | core, crypto, encoding, io-sffi, rt-base |
| `std-ml` | core, encoding, io-fs, io-sffi, rt-base, spec |
| `std-sosix` | async, core, crypto, encoding, io-fs, io-sffi, orch-contracts, rt-base |
| `std-messaging` | core, crypto, encoding, io-sffi |
| `std-security` | core, crypto, encoding, io-fs, io-sffi, messaging, net, orch-contracts, rt-base |
| `std-database-store` | async, core, crypto, encoding, io-fs, io-sffi, ml, orch-contracts, rt-base, sosix, spec, structural |
| `std-database-sql` | async, compress, core, crypto, database-store, encoding, io-fs, io-sffi, rt-base, sosix, traceability |
| `std-host-adapters` | async, core, crypto, database-sql, database-store, encoding, io-fs, io-sffi, orch-contracts, rt-base, sosix |
| `std-debug` | core, crypto, encoding, io-fs, io-sffi, net, rt-base, spec, structural |
| `std-baremetal` | core, debug, io-fs, io-sffi, rt-base, spec |
| `std-exec` | async, baremetal, compress, core, crypto, debug, encoding, host-adapters, io-sffi, rt-base, spec |
| `std-hardware-rtl` | baremetal, core, crypto, debug, io-sffi, rt-base, spec |
| `std-diagnostics` | core, crypto, database-sql, debug, encoding, exec, hardware-rtl, io-fs, io-sffi, rt-base, security, spec |
| `std-container` | core, crypto, database-sql, database-store, diagnostics, encoding, host-adapters, io-fs, io-sffi, net, orch-contracts, rt-base, sosix, structural |
| `std-ui-model` | core, crypto, encoding, io-fs, security |
| `std-tooling` | async, core, crypto, encoding, io-fs, io-sffi, rt-base, ui-model |
| `std-appfw` | core, encoding, io-fs, io-sffi, rt-base |
| `std-media` | compress, core, io-fs, rt-base |
| `std-ui-toolkit` | async, core, crypto, database-sql, diagnostics, encoding, io-fs, io-sffi, media, net, rt-base, spec, ui-model |
| `std-ui-shell` | core, crypto, debug, encoding, io-fs, io-sffi, net, rt-base, sosix, ui-model, ui-toolkit |
| `std-package` | async, core, crypto, database-sql, encoding, host-adapters, io-fs, io-sffi, orch-contracts, rt-base, ui-model |
| `std-http` | async, compress, core, crypto, database-sql, database-store, encoding, host-adapters, io-fs, io-sffi, media, messaging, net, orch-contracts, rt-base, security, structural |
| `std-auth` | core, crypto, http, io-sffi, net, rt-base |
| `std-scv` | compress, core, crypto, database-sql, database-store, encoding, io-fs, io-sffi, rt-base, sosix, spec |
| `std-test-runner` | core, crypto, database-sql, debug, diagnostics, encoding, exec, host-adapters, io-fs, io-sffi, orch-contracts, package, rt-base, scv, sosix, spec, structural, traceability |
| `std-test-replay` | baremetal, core, debug, encoding, io-fs, io-sffi, net, rt-base, sosix, ui-toolkit |
| `std-gpu` | async, baremetal, core, crypto, debug, encoding, http, io-fs, io-sffi, media, ml, rt-base, sosix, structural, test-runner, ui-model |
| `std-render2d` | core, crypto, diagnostics, encoding, gpu, io-fs, io-sffi, orch-contracts, rt-base, sosix, spec, structural, ui-model, ui-shell, ui-toolkit |
| `std-processing` | async, core, crypto, encoding, gpu, io-fs, io-sffi, render2d, rt-base, sosix, structural |
| `std-js` | core, crypto, encoding, exec, http, io-sffi |
| `std-browser` | async, compress, core, crypto, encoding, exec, gpu, http, io-fs, io-sffi, js, media, net, processing, render2d, rt-base, sosix, structural, ui-model, ui-toolkit |
| `std-skia` | core, crypto, encoding, gpu, io-fs, io-sffi, render2d, rt-base, ui-model, ui-toolkit, browser |
| `std-engine-physics` | core, rt-base, ui-toolkit |
| `std-engine-render` | core, engine-physics, gpu, io-fs, io-sffi, render2d, ui-model, ui-shell, ui-toolkit |
| `std-engine-core` | core, engine-physics, engine-render, gpu, io-sffi, rt-base, ui-toolkit |
| `std-render3d` | crypto, engine-render, gpu, io-fs, io-sffi, rt-base, ui-toolkit |
| `std-game` | appfw, core, crypto, encoding, engine-core, engine-physics, engine-render, io-fs, io-sffi, media, net, package, render2d, render3d, rt-base, ui-model, ui-toolkit |
| `std-mcp` | container, core, crypto, database-sql, diagnostics, encoding, host-adapters, io-fs, io-sffi, orch-contracts, package, rt-base, security, sosix, tooling, ui-shell |
| `std-orchestration` | container, core, crypto, database-store, encoding, host-adapters, io-fs, io-sffi, mcp, orch-contracts, package, rt-base, sosix |
| `std-editor` | async, core, crypto, diagnostics, encoding, game, io-fs, io-sffi, mcp, render2d, rt-base, tooling, ui-model, ui-toolkit |
| `std-lsp` | core, crypto, debug, diagnostics, editor, encoding, exec, gpu, io-fs, io-sffi, rt-base, skia, structural, test-runner, tooling |
| `std-enterprise` | core, encoding, http, io-fs, io-sffi, rt-base, spec |
| `std-wine` | container, core, rt-base, ui-model, ui-toolkit |

## 5. What the compiler must provide

The partition pays off only with these, in order. Items 1-3 block any memory
gain; 4-6 block correctness of a split build.

1. **Interface-only dependency reading** — prerequisite 1 of
   `doc/08_tracking/bug/library_unit_build_slice5_prerequisites_2026-11-13.md`
   (status: verification-pending; no spec lowers a unit without provider HIR).
   `lower_to_mir_with_target_context` lowers a module against the HIR of the
   whole closure. A unit build must lower its own modules against its
   dependencies' `iface.sdn` plus the body-free carrier
   (`driver_mir_shard_export_v1`). Until then a unit compile holds its whole
   import closure (§2), and a "unit build" is the whole-closure build with its
   objects filed per unit.
2. **One process per unit, sized by the unit.** The frontend must select the
   unit's own modules, not the entry closure (`selected=4275` today), and the
   process must exit when the unit's archive and receipt are written, so no
   HIR outlives its unit.
3. **Admission price from the unit, and no 9.0 GB floor.** The clamp in
   `shard_mem_clamp.spl` refuses every MIR worker at the default price
   (`SIMPLE_MIR_SHARD_WORKER_KB` overrides it) under `MemoryMax=6G`
   whatever the unit size, because its floor is 9.0 GB. The price must be
   `own modules x measured per-module cost + interface cost`, with the floor
   re-derived from measured unit builds
   (`bootstrap_full_cli_does_not_fit_6gb_library_units_no_help_2026-12-07.md`).
4. **A unit source set that is not one directory.** `library_unit_decl_parse_v1`
   takes the manifest directory as the unit, and
   `library_unit_source_files_v1` walks every `.spl` under it, nested manifests
   included. A domain unit spans up to 88 `<tier>/<domain>` locations (`core`),
   so either the manifest gains an explicit source list, or the files move so
   that each unit is one directory (§7, decision 1). In both cases a nested
   manifest's files must be subtracted from its parent.
   *Status 2026-12-10:* implemented as `project.source_paths` (decision 1(a));
   `library_unit_source_files_result_v1` subtracts nested manifests and the paths
   they list (`library_unit_source_list_v1_spec`). Its errors propagate (no
   fail-open form). Follow-up 2026-12-10: dynlib/static packaging partitions by
   source list (`library_unit_partition_v1.spl`): a listed unit owns exactly its
   listed files, rooted at the workspace (unit dir "."), a file listed by two
   units (`LIBRARY_UNIT_SOURCE_DOUBLE_CLAIM`) or a closure row no unit owns
   (`LIBRARY_UNIT_SOURCE_UNOWNED`) is an error, and unlisted units keep the
   directory-prefix rule minus listed files (`library_unit_partition_sources_v1_spec`).
   Only the two closure entry points honour lists: `library_unit_dynlib_build_project_v1`
   (no product caller, no Linux test, no family check) still refuses a listed unit
   with `LIBRARY_UNIT_SOURCES_UNSUPPORTED`. In a `simple-app` closure the listed
   route takes library owners other than the target only, and the `simple-std` /
   compiler hard routes apply only while those units are unlisted.
   Activation guard (2026-12-10): once any unit lists a `src/lib` source,
   every `src/lib` closure row must be claimed by a listed unit; an unlisted
   `simple-std` umbrella (hard route) or a target's directory prefix (a
   root-level manifest) never absorbs a stray, which is
   `LIBRARY_UNIT_SOURCE_UNOWNED`. So the umbrella must list its own sources
   (the tier-root `__init__` facades) at activation; a listed umbrella packages
   as is. Stage 3 layout: the full-CLI build's entry is `src/app/cli/main.spl`
   and the nearest manifest above it is `src/app/simple.sdn` (`simple-app`,
   no root `simple.sdn` exists), so the target directory is `src/app`.
   Carve-out (predates the guard): in a `simple-app` closure the
   primitive-static route runs BEFORE the guard, so an unlisted row in
   `src/lib/{core,pure,math,nogc_async_mut_noalloc}/`, one of the 14 top-level
   `src/lib/*.spl` primitive files, or the host's
   `src/lib/nogc_sync_mut/platform/<os>[/<cpu>]/` dir links into
   `libsimple-primitive-<os>-<cpu>.a` and never fails UNOWNED (nor is it
   family-filtered). Measured 2026-12-10: those dirs hold 0 files under a
   `gc_*` path segment (core 1, pure 6, math 6, nogc_async_mut_noalloc 188,
   platform 9). Row paths are folded lexically (`path_normalize`) before
   ownership, so `src/app/../lib/x.spl` is judged as `src/lib/x.spl`. A
   non-library (target) manifest that lists a `src/lib` source is refused
   (`LIBRARY_UNIT_TARGET_LISTS_STD`): target rows link unfiltered, so std must
   be listed by a library unit. Two modules of different families that
   sanitize to one staged object name (`a.b`, `a_b`) are refused
   (`LIBRARY_UNIT_OBJECT_NAME_COLLISION`): staging is write-once, so a
   name-derived family could label a gc object common after a reorder.
5. **Unit-aware module resolution.** 3,088 tier-less imports resolve by a tier
   search order that is written four ways in five places (§1). Per-unit builds need one
   order, and an import that resolves outside the importer's declared
   dependencies must be an error, not a silent pick.
   *Status 2026-12-10:* one order, `SOURCE_ROOT_STD_FAMILY_ORDER_V1`
   (`00.common/source_root_resolution.spl`; seed `STDLIB_FAMILY_SEARCH_ORDER`).
   At this base the five sites already agreed in content; they now read one
   definition. The admission rule (`library_unit_resolve_v1.spl`, direct
   dependencies only) runs in the three closure walks and is inert until a
   unit lists its sources (`library_unit_import_resolve_wiring_spec`).
   Follow-up 2026-12-10: the 10-family probes (closure core, go-to-end, deps
   scanner) read `..._ALL_V1` too (0 of 1,760 multi-family module paths change
   winner); the check covers worker memo hits (memo keyed by unit), SCV
   snapshot paths, and a broken manifest fails the scope
   (`app/cli/library_unit_closure_walk_spec` drives the real frozen walk).
6. **Family selection inside a unit.** 41 of the 54 units hold both `gc_*` and
   `nogc_*` modules. No-GC target presets (for example the wasm32-wasi preset,
   `target_presets.spl:166`) set `allowed_families` to
   `nogc_async_mut_noalloc`, `nogc_sync_mut`, `nogc_async_mut`, `common`, and
   unit archives are linked whole (receipt object lists or `--whole-archive`).
   The link set must select a unit's objects by family, or each unit must
   publish one archive per family.
   *Status 2026-12-10:* one archive per family per unit (decision §7.3). A
   static unit writes `lib<unit>.<family>.a` beside its whole `lib<unit>.a`
   when it holds two or more families (a family-less source goes to
   `.nofamily`, linked for every target); a target with `allowed_families`
   links only the allowed family archives (or objects, for the internal
   linker) in a closure with a listed unit; unrestricted targets and unlisted
   closures link the whole archive as before. Object families are recorded at
   build time (`object_families.txt`) and read back on reuse. Family is
   the first path segment naming a family. The dynlib path has no per-family
   shared libraries: a unit holding a disallowed family fails closed
   (`LIBRARY_UNIT_FAMILY_DYNLIB_UNSUPPORTED`). A wasm32 link set from a warm
   unrestricted cache holds no `gc_*` object (`library_unit_partition_sources_v1_spec`).
   Family work (sidecar, family archives, filtering) runs only for a closure
   with a listed unit; others write and link exactly what they did before.
   Known limits: `.nofamily` is whole-archived for every target; 6 `src/lib`
   files with no family segment import `gc_*` modules directly (count from
   review, not re-measured), so a wasm32 link reaching one should fail at link
   time on the missing gc symbol (read in review, not run); entry and
   primitive-static objects bypass the family filter.

Already in place and reused unchanged: the plan and cycle check
(`library_unit_plan_v1`), `iface.sdn` (`library_unit_iface_v1`), archive and
receipt (`library_unit_archive_v1`), link-set derivation
(`library_unit_link_v1`), dynlib units (`library_unit_dynlib_v1`), and the
order-independent type-symbol and MC/DC ids (row 22, verification-pending).

## 6. Staged migration

Each stage lands alone and has an acceptance check run inside
`systemd-run --user -p MemoryMax=6G -p MemorySwapMax=0`, `--jobs=1`.

**Stage 0 — graph gate (no manifest change).** Commit the unit map and the
back-edge baseline (549 rows) with a checker that recomputes the graph and
fails on a new back edge or a new upward import. Acceptance: checker passes on
the base, fails on a fixture that adds one back edge; its own run stays under
6 GB (the analysis here peaked far below that; it is `grep` + `awk`).

**Stage 1 — manifests.** Decide the source-set form (§7, decision 1). Remove
back edges until the baseline is empty: re-home files first (50 files remove
228 edges), then invert or move the rest. Add one `simple.sdn` per unit with
`type: library` and the dependencies of §4; `simple-std` becomes an umbrella
that depends on all 54. Acceptance: `library_unit_plan_v1` over all manifests
returns `Ok` with 54 std units and no cycle; existing `library_unit_*_spec`
stay green; a native build of one low-level unit whose closure is under 339 modules
(`std-crypto`, 145) finishes inside the 6 GB cgroup with
`SIMPLE_MIR_SHARD_WORKER_KB` set from its measured RSS. This stage claims no
memory win for the full CLI. Also implement §5 items 4-5. Acceptance: a nested
manifest's files are absent from its parent's `library_unit_source_files_v1`;
an import resolving outside the declared dependencies is an error (fixture).

*Manifests (2026-12-10), shipped inert.* The 54 manifests (the 54 units
less `std-scv`, which left `src/lib` with #15930, owner decision 2, plus
`std-web` split into `std-js` and `std-browser` on 2026-12-11) are
`src/lib/unit_manifests/<unit>/simple.sdn` (name `std-<unit>`), generated by
`scripts/check/gen-lib-unit-manifests.shs` from the unit map and the graph of
`check-lib-unit-graph.shs --emit-graph`; `--check` (row
`ci-lib-unit-manifests`, beside `ci-lib-unit-graph`) fails on any drift. The
directory is not `units/`: `std.units` is a live module path
(`common/units`). Source paths are `../../<path>`: a directory when every
`.spl` under it belongs to the unit, else its files; a unit's walk subtracts
only nested manifests, so a mixed directory is never listed. Dependencies are
the direct forward cross-unit imports (admission is direct-only); a back edge
is never declared, so the plan is the §2 order. Inside `src/lib` the
manifests are nested manifests of `simple-std`. The map unit `simple-std` (last
`order` line; the 9 tier-root `__init__` facades and `std_archive_root.spl`) is that umbrella. It gets no
manifest under `unit_manifests/`, and it LISTS its own files: under the
activation guards, once any unit lists a `src/lib` source, a row no listed
unit claims fails the build as UNOWNED, so nested-manifest subtraction alone
does not give the umbrella its facades.
`library_unit_std_manifests_spec` pins the plan (54 units, no cycle, and the
activated umbrella over all 54 in memory, with its facades listed) and a
census: every `src/lib` `.spl` row is claimed by exactly one listed unit, the
umbrella included, and the umbrella's list is exactly what the 54 units leave.

No build reads them yet: `src/lib/simple.sdn` does not depend on them, so no
closure walk reaches them and the import admission stays inactive. Their
presence does change one answer: `library_unit_source_files_v1("src/lib")`
now subtracts them and returns only the files the map gives `simple-std` (the
9 tier-root `__init__` facades and `std_archive_root.spl`). The only caller that can ask with that root is the
empty-`rel_files` fallback of `library_unit_iface_build_resolved_v1`.
**Activation** comes after the dynlib/static partition honours `sources`
(admission hole 4). It adds `source_paths` (the facades, `src/lib`-relative) to
the umbrella and replaces its `dependencies` with `../compiler_rust` plus
`unit_manifests/<unit>` for every unit (the block printed
by `gen-lib-unit-manifests.shs --report DIR`, file
`umbrella_dependencies.sdn`), and flips the spec's inert case. On activation,
admission reports every back-edge import line and every upward import as
`LIBRARY_UNIT_IMPORT_UNDECLARED`, listed by `--report` (`admission`,
`back_pairs`). That is a static whole-tree estimate, not a bound. A closure
walk checks only the files it reaches, so the real count can be lower. It can
also be higher: the checker's resolver is not the compiler's, and the imports
it cannot resolve (`unresolved`) are not counted. Back edges must therefore be removed before
activation. Adding them as dependencies does not help: most such pairs would
close a cycle (`back_pairs`, column 3).

*Opt-in activation (2026-12-11).* `SIMPLE_LIB_UNITS_ACTIVATE=1` activates
the umbrella in memory, and the file on disk stays unchanged. Every
library-unit reader takes manifest text from `library_unit_manifest_read_v1`
(`driver_build/library_unit_activation_v1.spl`): the admission scope, the
static and dynlib manifest closures, the interface builder's root manifest,
and `simple build units`. Each of them sees `src/lib/simple.sdn` with the 9
tier-root facades and `std_archive_root.spl` listed and `unit_manifests/<unit>` added for all 55 units, so the
scope and the packaging cannot disagree. Unset, the readers get the file's
bytes, which is today's single directory unit. If the opt-in is on but
activation cannot happen, the reader gets text that every parser refuses.
Tested by `library_unit_activation_v1_spec`:

- by default the Stage 3 scope (`src/app/cli/main.spl`) is `inactive`;
- with the opt-in it is `active`;
- a declared std-crypto -> std-core import is admitted;
- a reported back edge is refused;
- the activated `src/app` manifest closure (54 std units) partitions with no
  double claim.

The default is not flipped. Measured with the opt-in, the Stage 3 closure walk
(`_native_build_entry_closure("src/app/cli/main.spl", [src/app, src/lib,
src/compiler])`) stops at its first refusal and returns an empty closure:

    LIBRARY_UNIT_IMPORT_UNDECLARED: import 'std.nogc_sync_mut.sosix.secure_temp_dir'
    in src/lib/nogc_sync_mut/io/file_ops.spl (unit 'std-io-sffi') resolves to
    src/lib/nogc_sync_mut/sosix/secure_temp_dir.spl in unit 'std-sosix', which
    'std-io-sffi' does not declare as a dependency

That edge is one of the back-edge lines the generator's `--report` counts.
At release/1.0.0 `2a71dcb4d98` the report gives 204 admission rows: 145
back-edge lines in 50 pairs, 49 of which would close a cycle, plus 59 upward
imports. The walk stops at the first error, so a second walk measured the
reach instead. It ran at `bdc6721f17f` with the opt-in unset, gave scope
`inactive` and 1,746 files, 347 of them in `src/lib`. Joined against the
`2a71dcb4d98` report's `admission` rows, the Stage 3 closure holds the
importer of 24 of the 204 rows. All 24 are back edges and none is an upward
import. They form 8 pairs:

| Pair | Lines |
|---|---|
| rt-base -> io-sffi | 11 |
| io-sffi -> host-adapters | 4 |
| rt-base -> crypto | 3 |
| rt-base -> io-fs | 2 |
| io-sffi -> sosix | 1 |
| io-sffi -> diagnostics | 1 |
| encoding -> io-sffi | 1 |
| core -> rt-base | 1 |

This is an estimate. The source dirs passed to the walk were chosen by hand,
not copied from `bootstrap-from-scratch.sh`, and the join uses the static
resolver's view (§6 caveat above). The opt-in becomes usable for Stage 3 once
these 8 pairs are gone. The whole-tree baselines must be empty before the
default flips.

**Stage 2 — interface reading.** Implement §5 items 1-3. Acceptance: each of
the 54 units builds in its own process inside the 6 GB cgroup, peak RSS
recorded per unit in its `receipt.sdn`; the same unit lowered in two processes
with different sibling sets yields byte-identical objects (the verification stated in the
slice-5 record); a body-only edit in `std-core` rebuilds `std-core` only; the
upward-import baseline is empty (decision 2 applied).

**Stage 3 — bootstrap per unit.** `bootstrap-from-scratch.sh` Stage 2/3 builds
std units in level order, then the compiler and app units, then links from
unit archives or dynlibs. Acceptance: the `compiler_cli_build` row and the
Stage 3 full-CLI build each finish inside `MemoryMax=6G` with `--jobs=1` (the
"done when" of the 6 GB bug record), and the linked binary passes the existing
Stage 3 fixpoint check. Also implement §5 item 6. Acceptance: a wasm32-wasi
link set contains no `gc_*` object.

The compiler (`src/compiler`, 2,968 files) and the app (`src/app`, 4,062
files) need the same treatment before Stage 3 can pass; their numbered layers
and sub-apps are the natural units. That partition is not part of this design;
it is `doc/05_design/lib/stdlib/compiler_app_library_units.md`
(56 units, 55 populated, gate `check-compiler-app-unit-graph.shs`).

## 7. Owner decisions

**Answered 2026-12-10.** The owner chose the recommended option on all seven:

1. Source sets are manifest lists (a): no file moves, the tiers stay.
2. The lib parts that import app or compiler code (`debug`, `scv`, `lsp`,
   `dap`, `test_runner`, `mcp`, `gpu_lane`) leave `src/lib` and live with
   their apps.
3. One archive per family per unit.
4. The `gc_sync_mut` facades stay inside each domain unit.
5. `std-web` is accepted at 334 code modules. Superseded 2026-12-11: split
   into `std-js` (every `js/` directory, `lua`, `script_host`) and
   `std-browser` (`gpu/browser_engine`, `web`, `browser`); 0 imports from the
   JS side to the browser side, 30 the other way. The census rows in this
   document predate the split.
6. 54 units in 25 levels. (Count note, 2026-12-11: 55 manifests after `std-scv` left, `std-web` split into `std-js` and `std-browser`, and Stage 1 round 3 added `std-sosix-base` and `std-net-io` and emptied `std-lsp`.)
7. Stage 1 (file re-homing included) lands on `release/1.0.0`.

**Stage 0** is `scripts/check/check-lib-unit-graph.shs` (row
`ci-lib-unit-graph`, the non-required extended job), with the unit map
(`scripts/check/lib_unit_graph/unit_map.txt`, Appendix A as rules) and two
baselines. It is not in the required job: there it would run BASE's map and
baselines against a tip-exact whole tree, so a Stage 1 re-homing (a map edit)
could not pass, and a back edge landing between baseline and merge would fail
every later PR. Promotion needs a merge-base-relative mode first, as
`check-nil-option-reader-mix.shs` has. With the §1 reading (no extra forms,
old search order) it reproduces this document exactly at `7b94b2a478b`: 549
back edges, row for row against the PR #15170 list, and 347 upward imports.
With the corrected reading of §1 it finds 572 and 348 there. At release/1.0.0
`986b4ae8033` the baselines hold **594 back edges and 349 upward imports**
over 10,429 files. Two domains created after the measurement were mapped by
the nearest rule (`spk` -> `compress`, `domain_pack` -> `enterprise`). An
unmapped file fails the run (the extended job runs the head's map, so a new
domain lands with its map line). Rows carry no line numbers.

The questions as they were put:

1. **Source-set form.** (a) manifest lists source directories and files, tiers
   stay as they are; or (b) files move to `src/lib/<unit>/<tier>/...` so a unit
   is one directory. (a) is a compiler change and no file moves; (b) rewrites
   import paths across the tree.
2. **Upward imports.** Do `debug`, `scv`, `lsp`, `dap`, `test_runner`, `mcp`, `gpu_lane`
   and the smaller cases of §3 leave `src/lib` to live with their apps, or do the 347
   imported app/compiler pieces move down into std units?
3. **Family inside a unit** (§5 item 6): per-family object selection at link,
   or one archive per family per unit.
4. **Facade tiers.** `gc_sync_mut` is 859 facades of 869 files. Keep the
   facades inside each domain unit (as proposed), or drop the tier and have
   importers name the backing module.
5. **Oversize units.** Accept `std-web` at 334 code modules, or require the
   JS engine and the browser engine to be decoupled first (100 edges).
6. **Granularity.** 54 units and 25 levels as proposed, or the 37-unit first
   pass (largest unit 742 files), which is simpler but does not fit 6 GB per
   unit without further compiler work.
7. **`release/*` scope.** Whether stage 1's file re-homing may land on
   `release/1.0.0` or waits for the next line.

## 8. Limits of this analysis

- Imports are read from source text. Imports inside multi-line strings are
  counted when they resolve; implicit prelude imports are not counted. The
  Stage 0 checker reads one line at a time, so an export list whose `from M`
  follows a name on a later line is missed (the closing `} from M` line is
  read).
- `mod a.b` (188 of the 301 `mod` lines are dotted, mostly in tier-root
  `*_utils.spl` facades) names the sibling `.b`; the parser marks a dotted
  `mod` invalid (`child-invalid`). The checker graphs the ones whose sibling
  exists; 109 relative imports do not resolve and are not edges.
- The checker's search order follows `resolve()` for `src/lib`; it does not
  model numbered (`NN.name`) directories, `variants/` roots, `.shs` modules, or
  non-tier `src/lib` directories as a seventh tier, and it keeps the longest
  module prefix of a path that ends in symbol names.
- Tier-root files and the `nogc_sync_mut/io` split were assigned by file-name
  rule, not by reading each file.
- The order of §2 was found by local search (move one unit at a time to the
  position with the fewest back edges); it is not a proven minimum.
- 16,015 kB per module is an admission price, not a measured RSS; per-unit RSS
  is first measured in stage 1.
- About 176 spec/test files inside `src/lib` are counted (the
  `debug -> diagnostics` example is `lldb_dap_spec.spl`).
- Closure sizes count `src/lib` only. Units with upward imports (§3) also pull
  compiler or app modules.

## Appendix A. Complete unit map

This is the definition the numbers above were computed from. Rules apply in
this order; the first match wins. `<tier>` is any of `common`,
`nogc_sync_mut`, `nogc_async_mut`, `nogc_async_mut_noalloc`, `gc_async_mut`,
`gc_sync_mut` and the four `*_immut` tiers; a **domain** is the directory
directly under a tier, or a non-tier directory directly under `src/lib`.

1. Files directly in `src/lib/`: `io_runtime.spl` -> `rt-base`; `zzdd_*` -> `core`;
   the rest by the file-name rule (rule 2).
2. Files directly in a tier directory, by file-name prefix: `wine_`, `proton` ->
   `wine`; `mimalloc`, `allocator`, `gc`, `rc`, `atomic`, `memory_leveling`,
   `intrinsics`, `runtime_`, `simd`, `lazy_val`, `package_ffi`, `package_sffi`,
   `target`, `pe_coff` -> `rt-base`; `async`, `actor_`, `gen_`, `mailbox`,
   `supervisor`, `thread_`, `coroutine`, `generator`, `concurrent`, `effects`,
   `monitor`, `parent_commit` -> `async`; `gpu` -> `gpu`; `io_runtime` ->
   `io-sffi`; `io` (exact name) -> `io-sffi`; other `io*`, `path`, `glob`, `binary_io`, `process`, `platform`,
   `host_limits`, `log`, `resource_tracker`, `timing`, `conf`, `config_parser`,
   `db_atomic`, `message_transfer` -> `io-fs`; `net`, `udp_`, `ftp_`, `amqp_`,
   `http_`, `oauth`, `aws_sig` -> `http`; `gzip_` -> `compress`; `json_`,
   `html_parser`, `markdown` -> `encoding`; `debug`, `diag`, `fault_`, `perf`,
   `coverage`, `mcdc`, `fuzz`, `aop_debug` -> `diagnostics` (`debug.spl` itself -> `debug`); `spec`, `spipe`,
   `test_` -> `spec`; anything else -> `core`.
3. `enterprise_*` domains -> `enterprise`. `contracts/sosix` -> `sosix`.
   `structural/parse` -> `encoding`. `common/engine` -> `ui-toolkit`.
4. Files directly in `nogc_sync_mut/io/` whose name starts with `linux_`,
   `windows_`, `darwin_`, `host_`, `group_`, `machine_`, `retained_`,
   `freebsd_`, `illumos_`, `local_`, `held_`, `privdrop_`, `anchored_`,
   `descriptor_`, `journal_`, `snapshot_`, `self_`, `kernel_`, `profiled_`,
   `shared_` -> `host-adapters`. Every other `io` domain file -> `io-sffi`.
5. `<tier>/gpu/engine2d` -> `render2d`; `<tier>/gpu/engine3d` -> `render3d`;
   `<tier>/gpu/browser_engine` -> `web`.
6. `<tier>/engine/physics` -> `engine-physics`; `engine/{render,sprite,scene,
   animation}` -> `engine-render`; other `engine/*` -> `engine-core`.
7. `common/ui` -> `ui-model`; the `ui` domain of every other tier -> `ui-toolkit`.
8. `<tier>/src/` is a mirror directory, not a domain, and is split by sub-domain:
   `src/testing` -> `spec`; `src/{collections,core,math,map,set,hash,
   array_builder,text_utils,time,table}` -> `core`; `src/{dl,tensor,exp}` ->
   `ml`; `src/tooling` -> `tooling`; the rest (`aop`, `di`, `decorators`,
   `context_manager`, `config`, `db`, `infra`, `app`) -> `appfw`.
9. Every other domain, as listed below (`name n` = domain and its file count
   in that unit; `x/ (root)` = the non-tier directory `src/lib/x`).

- `std-core`: src 95, <tier>/*.spl 91, ptr 28, buffer 19, <root>/*.spl 18, math 16, persistent_map 16, persistent_sorted_map 12, persistent_vec 12, hash 9, atom 8, combinators 8, persistent_trie 8, bytes 7, config_core 7, collections 7, complex 6, date 6, math/ (root) 6, parser 4, persistent_list 4, persistent_set 4, ref 4, versioned 4, iterator 3, text 3, units 3, i18n 3, tag_query 3, sort 2, string 2, core 1, regex_engine 1, term 1, types 1, unicode 1, core/ (root) 1
- `std-encoding`: encoding 35, structural/parse 25, sdn 17, json 13, <tier>/*.spl 9, markdown 8, cbor 6, yaml 5, css 4, base_encoding 3, diagram 3, html 2, sdn/ (root) 2, serialization 1, encoding/ (root) 1
- `std-rt-base`: sffi 103, <tier>/*.spl 80, simd 41, ffi 24, unsafe 17, rt_hal 15, sffi/ (root) 7, memory 4, cpu_tier 3, mem 3, mem_infra 2, <root>/*.spl 2
- `std-crypto`: crypto 64, jwt 9, crypto/ (root) 9, aes 8, bcrypt 7, crypto_accel 3, cert 2
- `std-structural`: structural 107, composition 50, mdsocpp/ (root) 6, svmg 5, compiler_artifact_service/ (root) 3, compiler/ (root) 3, hir 1, spm 1
- `std-traceability`: traceability 89
- `std-orch-contracts`: contracts/container 80, contracts/orchestration 63, contracts/mux 21, contracts/execution 18, build_manager 17, contracts/* 11, contracts/provider_cli 5, contracts/security 5, contracts/os 3, contracts/storage 3
- `std-async`: <tier>/*.spl 27, async 26, kernel_plugin 23, concurrent 23, async_host 22, actor 5, async_ring 5, actor_snapshot 4, lifecycle_persistence 2, fiber 2, channel 2, esync 1
- `std-net`: tls 43, net 37, tcp 37, websocket 26, dns 16, quic 4, bgp 4, dtls 4, ipsec 4, net_server 2
- `std-io-sffi`: io 390, <tier>/*.spl 8
- `std-io-fs`: <tier>/*.spl 49, fs_driver 48, platform 34, fs 28, env 22, file_system 21, shell 17, process 13, source 7, <root>/*.spl 5, log 5, process_set 5, sys/ (root) 5, env_access 4, win_fs 3, host_io 3, source_change 2, log/ (root) 2, path 2, command 1, env/ (root) 1, fsync 1, dual_fs 1
- `std-spec`: spec 94, src 53, mcdc 14, testing 12, test 12, examples 11, spipe 10, <tier>/*.spl 9, mission_critical 6, verification 5, spipe_process_harness 5, doctest 3, experiment 2, critical 1, spipe_knowledge 1, spy 1
- `std-compress`: compression 78, compress 49, archive 8, <tier>/*.spl 4
- `std-ml`: pure 56, src 52, torch 39, linalg 19, science_math 18, scipy/ (root) 17, ndarray 9, pure/ (root) 6, ml 4
- `std-sosix`: sosix 75, contracts/sosix 12, posix 1
- `std-messaging`: kafka 28, mqtt 28, smtp 27, stomp 24, redis 9, imap 5
- `std-security`: security 110, privilege 9, sbom 2, provenance 1, redaction 1, trust 1
- `std-database-store`: db 118, storage 57, search 33, cache 21, storage_roots 15, simple_db_if 12, df 12, web_db_offload 8, spostgre_if 6
- `std-database-sql`: database 187
- `std-host-adapters`: io (host adapters) 160
- `std-debug`: debug 303, <tier>/*.spl 1
- `std-baremetal`: baremetal 125, driver 20, qemu 15, hal 6
- `std-exec`: jit 35, runtime 10, exec_contract 7, execution 7, linker 5, plugin 5, link_working_set 5, script_cache 4, elf 1, pe 1
- `std-hardware-rtl`: hardware/ (root) 204, hardware 44, isa 2
- `std-diagnostics`: sanitizer 72, trace 48, dap 38, benchmark 33, <tier>/*.spl 19, failsafe 16, diagnostics 13, mem_tracker 13, incident 10, perf 8, crash 2, monitoring 1, report 1, debug_doctor 1
- `std-container`: container 179, container_policy 8, oci 5, container_session 2
- `std-ui-model`: ui 208
- `std-tooling`: cli 38, src 30, tooling 18, lint_kernel 11, cli_output 11, tooling_kernel/ (root) 10, app_interface 5, build_progress 4, lint/ (root) 4, ponytail 3, bug 2, feature 1, tooling/ (root) 1
- `std-appfw`: src 36
- `std-media`: image 15, media 10, audio 6, video 3, animation 2, imaging 2
- `std-ui-toolkit`: ui 45, tui 40, web_ui 40, common/engine 27, ui_test 26, text_layout 18, drawing 14, render_scene 13, color 8, layout 6, office 4, rich_text 3, tile 2
- `std-ui-shell`: terminal 60, tiny 31, compositor 27, desktop 24, tmux 5, wm 5, window_protocol 4, display_protocol 2
- `std-package`: package 126, task_runner 24, dependency_tracker 12
- `std-http`: http 120, http_server 73, web_framework 58, http_client 32, <tier>/*.spl 26, hpack 7
- `std-auth`: oauth 28, oidc 8, saml 5, ldap 5
- `std-scv`: scv/ (root) 187
- `std-test-runner`: test_runner 284
- `std-test-replay`: replay 208, play 64
- `std-gpu`: gpu 96, slang 80, renderdoc 23, compute 16, gpu_lane 14, cuda 12, gpu_driver 12, <tier>/*.spl 11, gpu_runtime 8, gpu_profile 1
- `std-render2d`: gpu/engine2d 245
- `std-processing`: processing 131
- `std-web`: gpu/browser_engine 219, js 109, web 38, js/ (root) 10, script_host 3, browser 1, lua 1, web/ (root) 1
- `std-skia`: skia/ (root) 117, blink/ (root) 42, viz/ (root) 12, cc/ (root) 9, gui/ (root) 8, content/ (root) 2
- `std-engine-physics`: engine/physics 152
- `std-engine-render`: engine/render 99, engine/animation 21, engine/scene 21, engine/sprite 15
- `std-engine-core`: engine/audio 38, engine/core 33, engine/component 29, engine/resource 23, engine/llm 21, engine/net 15, engine/input 12, engine/build 9, engine/scripting 9, engine/ui 9, engine/ai 6, engine/__init__ 2, engine/mod 2
- `std-render3d`: gpu/engine3d 129
- `std-game`: game2d 97, game_net 28, ecs 18, game3d 10, game 8, sfm 7, steam 5
- `std-mcp`: mcp 148, mcp_sdk 67, llm 38, hooks 32, daemon_sdk 24, llm_diagnostics 17
- `std-orchestration`: orchestration 115, service 28, workspace_policy 4
- `std-editor`: editor/ (root) 136, editor 36
- `std-lsp`: lsp 102, notebook 15
- `std-enterprise`: payment 26, enterprise_store 6, enterprise_sale 5, enterprise_session 4, enterprise_finance 4, enterprise_booking 3, enterprise_channel 3, enterprise_hcm 3, enterprise_outbox 3, enterprise_payment 3, enterprise_procurement 3, enterprise_restaurant 3, enterprise_assets 2, enterprise_crm 2, enterprise_expense 2, enterprise_fulfillment 2, enterprise_fx 2, enterprise_gl 2, enterprise_inventory 2, enterprise_loyalty 2, enterprise_manufacturing 2, enterprise_notifications 2, enterprise_pricing 2, enterprise_project 2, enterprise_quality 2, enterprise_returns 2, enterprise_storefront 2, enterprise_subscription 2, enterprise_support 2, enterprise_tax 2, enterprise_transfer 2, enterprise_warehouse 2
- `std-wine`: <tier>/*.spl 87

**Stage 1 re-homing (2026-12-10).** Single files are reassigned by the
"Stage 1 re-homing" section of `scripts/check/lib_unit_graph/unit_map.txt`,
which sits above rules 1-9 and overrides them; no file moves on disk. Slice 1
re-homes 38 files with 34 lines (each removes 3 or more back edges, or is the
tier twin of such a file) and takes the baseline from 594 to 442 back edges.
Every line was admitted only if no back-edge row of a new label appears
(a surviving back edge of a moved file keeps its `A -> B` row). Files of the
units that leave `src/lib` (decision 2) are not re-homed and are not targets.
Slice 2 re-homes 37 more files with 26 lines (each removes 2 back edges, or
is a tier twin), 442 -> 389. Slice 3 re-homes 93 more files with 83 lines
(each removes 1 back edge, or is a tier twin), 389 -> 288. Candidates whose
tier twins could not follow without a new row (`net/tcp`, `env/variables`,
`process_limits`, `http_client/types`, `gpu_driver/mod`) were dropped.
Slice 4 re-homes `common/debug/capability` (no imports; 12 `contracts/mux`
importers) to `orch-contracts`, so it stays in `src/lib` when `debug` leaves,
288 -> 276. Slice 5 re-homes the 9 files of `common/engine/interaction`
(hit testing and pointer events used by `ui/panel2d`) to `ui-model`, 276 -> 269;
single-file moves could not find it, a co-move search did. Slice 6 re-homes
`io/retained_file_abi` and `io/host_identity_store_abi_v1` to `io-sffi`, which
puts one of the two remaining cross-unit file cycles in one unit, 269 -> 268.
The other (29 files around `io_runtime`, over `rt-base`, `io-sffi`, `sosix`,
`host-adapters`) needs code changes: every whole-cycle move adds rows.

**Review correction (2026-12-10, Fable review of slices 1-6).** Twenty-two
re-homes that fit by name or by count rather than by meaning were dropped,
and their back-edge rows restored (268 -> 317; every row is one of the 594 of
the Stage 0 baseline): the five `structural/parse` scanner providers (they
stay in `encoding`, where §2 puts `structural/parse`); `io/linux_process_owner`,
`io/group_process_owner`, `io/windows_process_owner` and
`io/windows_memory_cap_probe_v1` (`linux_*` / `group_*` / `windows_*` are
`host-adapters`); `crypto_accel/{cuda,vulkan}_session` (crypto-owned);
`common/wfc`, `src/collections/site_counters`, `common/media/core`,
`script_host/script_compile_config`, `examples/testing/smoke_test_example`,
`spec/engine_probe`; and, on review of meaning, `contracts/sosix/service_ids_v1`
(a frozen SOSIX id table), `tooling_kernel/{contract/model,plugin_adapter/adapter}`
(tooling), `render_scene/executor` (a scene rasterizer, ui-toolkit) and
`web/logging`. Kept, with the reason:

- `sdn/value` -> core: `SdnValue` / `SdnSpan` are plain value types with no
  parser and no imports; core's config readers hold them.
- `compute/placement_contracts` (5) -> structural: pure data contracts
  (semantic ids, handles, residency tiers, planner records), no GPU code;
  structural execution profiles embed them.
- `noalloc/execution/mod` -> baremetal: routes test and debug execution to
  local or on-target adapters, the baremetal execution path.
- `database/atomic` -> sosix: atomic create/publish/rename of files over
  `sosix.fs_v1`; an OS file primitive, not SQL.
- `processing/numeric_index` -> core: a generic numeric-key index (insertion-
  ordered duplicate chains) that imports only core.
- `common/api_registry` -> encoding: a reader that parses the API registry
  SDN; it imports only the SDN parser and text helpers.
- `sffi/process_memory` -> host-adapters: probes host commit headroom through
  the host process ABI for shard admission.

`concurrent/mutex` is split by tier: `nogc_sync_mut/concurrent/mutex` (232
lines, the implementation) is in `rt-base`; `nogc_async_mut/concurrent/mutex`
(17 lines) stays in `async`, because moving it adds a back-edge row. The
tier-less `use std.concurrent.mutex` of `gc_async_mut/http_server/ssr_submitter`
resolves to the `nogc_async_mut` copy (edge `http -> async`). The Rust seed
agrees: `gc_async_mut` has no copy, so it falls back to
`STDLIB_FAMILY_SEARCH_ORDER` (`module_resolver/mod.rs`), which also starts at
`nogc_async_mut` (read, not measured; corrects the slice-6 wording, which named
the seed's importer-tier `VARIANTS` list as its search order). The import is
still tier-less; naming the tier is the fix (D2).

`io-sffi` size, counted with the loose facade rule (a file is a facade when
every line is blank, a comment, a docstring, or an import/export form
including multi-line lists): 257 code modules at Stage 0, 275 after slice 6,
268 after this correction.

**Stage 1 moves out of `src/lib` (owner decisions 2026-12-10).** `lsp` (102
files in four tier copies) moved to `src/app/lsp/<tier>/`; its module paths
`std.<tier>.lsp.X` became `app.lsp.<tier>.X` and every importer was rewritten.
Tier-less `import lsp.X` lines inside it now name their own tier
(`app.lsp.<tier>.X`), which is what the Rust seed resolved them to; the
self-hosted resolver (`TIER_PRECEDENCE`) used to pick the `nogc_async_mut`
copy for them. `nogc_sync_mut/lsp/lsp_code_action` stays in `src/lib`, in
`std-tooling` (the compiler fix tool imports it). Upward imports 349 -> 297.

`dap` (38 files in two tier copies) moved to `src/app/dap/<tier>/`
(`std.<tier>.dap.X` -> `app.dap.<tier>.X`), with three files that belong to it
by meaning: `baremetal/dap_comm_adapter` (wraps a DAP `DebugAdapter` as a
transport; `baremetal/mod` imported it and used nothing from it, the import is
dropped), `debug/remote/protocol/dbgeng_debug_service_adapter_v1` (the
DebugServiceV1 bridge over the DbgEng DAP adapter) and the DAP adapter specs
`debug/formats/test/{dap_live,dbgeng_adapter,lldb_dap}_spec` (both tiers).
Leaving them in `src/lib` would have turned their imports into new upward rows.
Privately imported functions of the moved files became `pub` (their
`private_import_baseline.txt` rows are dropped, none added). Back edges
317 -> 305, upward imports 297 -> 279.

`gpu_lane` (15 modules plus its kernel assets `svmg_*_kernel.{ptx,spv,spvasm,metal}`
and their `.sha256` sidecars, which name files by basename) moved to
`src/app/gpu_lane/` (`std.gc_async_mut.gpu_lane.X` and `std.gpu_lane.X` ->
`app.gpu_lane.X`; kernel path strings follow). Its three notebook importers
`notebook/{cuda_exec,vulkan_exec,gpu_mode_probe_live}` moved to
`src/app/gpu_lane/notebook/`; nothing left in `src/lib` imports them. The
fourth lib importer, `test_runner/test_executor_hosted_lanes` (four gpu_lane
imports and two kernel paths), moved to its only importer's directory,
`src/app/test_runner_new/`, ahead of the test_runner move. Back edges
305 -> 300, upward imports 279 -> 273.

`mcp` (145 files in two tier copies, including `mcp/dap`) moved to
`src/app/mcp/<tier>/` (`std.<tier>.mcp.X` -> `app.mcp.<tier>.X`; tier-less
`std.mcp.X` -> `app.mcp.nogc_async_mut.X`, the copy the seed's fallback order
picks; `config/di.sdn` follows). Three files stay in `src/lib`, because lib code
outside mcp imports them: `nogc_async_mut/mcp/helpers` (JSON quote and brace
constants, imported by ten `llm` modules) with its `helpers_compat`, and
`nogc_async_mut/mcp/session` (the debug `SessionManager`, imported by
`debug/coordinator`; it keeps its `compiler.core` upward row until debug
moves). Privately imported functions of the moved files are `pub` now (83
`private_import_baseline` rows dropped). Back edges 300 -> 298, upward imports
273 -> 268.

`test_runner` moved to `src/app/test_runner/<tier>/` (269 of its 284 files over
five tier directories; the `gc_*` and `nogc_async_mut` copies are facades over
`nogc_sync_mut`). Every `std.[<tier>.]test_runner.X` and bare
`<tier>.test_runner.X` reference was rewritten to the file the seed binds
today: a tier-less import from `src/lib/<tier>/` takes its own tier first,
anything else the family order (`nogc_async_mut` first). A target that moved
becomes `app.test_runner.<tier>.X`; a target that stays is named
`std.<tier>.test_runner.X`. Fifteen files stay in `src/lib`, because lib code
outside test_runner imports them (`notebook`, `tag_query`,
`editor/services/diagnostics`) and the closure of their own test_runner
imports: `test_runner_files`, `test_runner_types`, `test_runner_coverage`,
`test_manifest`, `test_manifest_scanner` (both tiers), `test_level_detect`,
`test_executor_composite_parse` (both tiers), `mode_filter`,
`fixture_discovery`, `doctest_extract`, `compiler_select` and
`sdoctest/{extractor,types}`. Two moved files named a tier-less std module that
their own tier defines (`std.spec.in_development`, `std.log`); they now name
`nogc_sync_mut` explicitly so the binding does not change with the importer's
location. Upward imports 268 -> 247; back edges stay 298.

`debug` moved to `src/app/debug/<tier>/` (263 of its 298 tier files, from
`common`, `gc_async_mut`, `nogc_sync_mut` and `nogc_async_mut`; the
`hardware/debug` VHDL assets are not code and stay). References were rewritten
with the same seed-binding rule as test_runner. Thirty-five files stay in
`src/lib`, because lib code outside debug imports them (`jit`, `notebook`,
`common/contracts/mux`, `terminal`, `baremetal/transport`,
`hardware/riscv_common`, `debug_doctor`, `replay`) and the closure of their
own debug imports: the `common/debug` contracts (`capability`, `contracts_v1`,
`session_core`, `debug_target`, `profile_target`, `debug_profiler`), both
`coordinator`s with `formats/{debug_provider,debug_types}`, and the
`remote/{exec,protocol,replay}` pieces the JIT and baremetal transports drive.
`mcp/session` therefore stays in `src/lib` too. A spec file run as the test entry
does not get the own-tier preference (the seed resolves an entry file's
tier-less imports in family order), so the moved `nogc_sync_mut` debug specs
name the `nogc_async_mut` modules they bound before (13 files, 34 imports). Back edges 298 -> 286, upward
imports 247 -> 139.

**Facade slice (2026-12-10).** Code and map changes for facades, 286 -> 261
back edges on top of `release/1.0.0` (upward imports unchanged at 139). Eight
dangling `gc_*_mut/{package_ffi,spostgre_if/*}` facades are deleted, and with
them the map rules `file any package_ffi` and `dir any spostgre_if`, which no
file matched. The six path-free wrappers of `nogc_sync_mut/io_runtime` (env
read, clocks, sleep, `hash_text`) and their five externs leave `io_runtime`,
which re-exports them, split by unit: `hash_text` / `rt_hash_text` go to the
import-free leaf `nogc_sync_mut/hash_prim` (unit `core`, grant
`sosix.hash_prim`), which the core collections `hashmap`, `hashset` and
`persistent_map` import directly; env read, clocks and sleep go to
`nogc_sync_mut/rt_prims` (unit `rt-base`, grant `sosix.rt_prims`, re-exports
`hash_prim`), because they are runtime base, not core. Two `core -> rt-base`
rows into `rt_prims` are accepted residual: `i18n/bundle` (env read) and
`core/decorators` (monotonic clock) are core files that read the runtime.
The map adds `order simple-std` as the last order line: the umbrella
unit of §6 Stage 1 that depends on all 54, holding the 9 tier-root
`<tier>/__init__.spl` facades. `<tier>/dual_fs` (the dual-run
effect-comparison harness over `spec/dual_run`) goes to `spec`, `<tier>/atom`
and `<tier>/ref` to `rt-base`, and the 20-line root `io_runtime.spl` facade to
`io-sffi`. That last line relabels 9 rows (`core`/`encoding -> rt-base` to
`-> io-sffi`) and adds 8 back edges the old `rt-base` label hid: six rows from five
`rt-base` files (`sffi/{io,system,dynamic,dynlib_exact_admission_v1}`,
`rt_hal/dual_run_ledger`), `tls/certificate` (net) and
`composition/provider_publication_owner_v1` (structural). Baseline delta
against `release/1.0.0`: 44 rows removed, 19 added (those 17 `-> io-sffi`
rows plus the two `rt_prims` residuals).

**Stage 1 code slices (low/io/ui, 2026-12-10).** Back edges 261 -> 175 on
top of the facade slice, upward imports stay 139; no row was added (86
removed). By code, 48 rows (low 12, io 15, ui 21): a symbol moves to the unit
that owns its meaning, or an unused import goes (scalar UTF-8 decode and the
AES S-box table into core, `CodecError` into compress, `DamageRect` into
ui-model, the web_ui DOM contract and logger, the ProcessingIR artifact
contract into gpu, retained flat ZIP beside `retained_file`, wall clock and
env reads below io, dbfs id-list helpers into the store). By re-home, 38 rows
from 22 map lines (low 8 from 5, io 2 from 3, ui 28 from 14), each admitted on
its header's meaning, not on row count. `script_host/script_compile_config`
-> exec is re-admitted: it was among the 22 dropped above, but its header and
design doc make it the background script compilation and packed-library
cache policy, the same family as `script_trust` (already exec); its importers
are the four `script_cache` files and it imports no web code. Three lines
pass only with a partner (kernel_plugin `contracts` + `status` beside `ids`,
both tiers of `fs/nvfs`, both tiers of `render_scene/engine2d_executor`).
Dropped on review (Fable, 2026-12-10), 5 rows restored: the sync
`kernel_plugin/{generation,status}` -> rt-base pair (two files picked out of
the kernel-plugin registry for one `sffi/dynlib_generation_v1` importer, 3
rows) and `cuda/peer` -> io-sffi (one CUDA driver binding picked out of the
gpu `cuda` directory, 1 row) fit by count; and `paint_chunk_rasterizer` keeps
`oracle_fill_const` (its header names the scalar oracle as ground truth, so
a local copy of the store loop is not an ownership fix, 1 row). Not applied:
`platform_measurement_observation` -> crypto (a neutral measurement contract
that crypto only consumes) and `sosix/network`, `secure_temp_dir` -> rt-base
(weak by meaning). Residual 175. Before the facade slice the same tree left
200: 138 ordinary rows the lanes left (low 46, io 84, ui 8: io wraps that
follow async/net order, host-adapter dispatch, real skia/font dependencies,
and the `tls/hkdf` + `key_schedule` imports of `src.os.crypto` that the
checker resolves to appfw, a gate resolution bug), 31 in the `io_runtime`
cycle, 15 facade rows, 16 of units leaving `src/lib`; the facade slice takes
a net 25 off that (44 removed, 19 added), and the per-reason split of those
25 was not re-derived. By source unit the 175 are io-sffi 29, rt-base 23,
encoding 18, host-adapters 17, net 16, core 15, io-fs 11, sosix 10, others
36; 50 rows point at io-sffi, 20 of them at `io_runtime`. `std.sffi.wall_clock`
and `nogc_sync_mut/rt_prims` (both rt-base) now each wrap
`rt_time_now_unix_micros`; merging the two is a follow-up.

**Stage 1 round 2 (2026-12-11).** Back edges 174 -> 145 on `release/1.0.0`
(175 when the lanes started; the release dropped one stale `io_runtime` row
itself). Upward imports 57 -> 59. No back-edge row was added apart from five
relabelled by the gate fix below.

By code, 7 rows: `dir_create_private_exclusive_v1` moves beside its adopt
owner `io/linux_helper_root_v1` (it creates through `directory_create_mode`);
`windows_process_path_valid_v1` moves to `io/windows_process_text`; the
Windows memory headroom snapshot moves into `sosix/windows_memory_v1`, the
SOSIX memory authority that used to re-export it (a stateless probe, not a
process owner; the owner re-exports the names); the `ssh_serial` native path
takes the Simple binary path from its caller instead of importing the MCP
SDK; `provider_generation` takes the measured image digest from
`provider_generation_static_image_v1`, which keeps the public
`provider_generation_issue_static_v1` (the image is now measured before the
identity check; receipts are unchanged, and the digest-taking entry is
`pub(package)`); absolute URL parsing moves from `http_client/types` into
`http/url`; the `GpuBackendProbe` seam moves to
`debug_doctor/gpu_backend_probe`. `scripts/check/no_direct_rt_allowlist.txt`
gains `sosix/windows_memory_v1.spl` and loses `io/windows_process_owner.spl`
and `io/dir_entry_ops.spl`: the one `rt_host_memory_headroom_bytes_v1` call
site moved with the snapshot (owner: the SOSIX Windows memory authority;
reason: this paragraph), and the other two files hold no direct `rt_*` call
any more.

By gate fix, 2 rows, and 5 relabelled. `check-lib-unit-graph.shs` resolved a
module path by shortening it inside the first tier before trying the next
tier at full length; the loader walks the whole path inside one base and has
no prefix fallback. A tier that holds the full path now wins. Relabelled
(same importer, same unit pair): `async/future`, `dns/resolver` and
`net_server/listener` -> `common/io/types` (was `nogc_async_mut/io/__init__`),
and `fs_driver/{nvfs_driver,nvfs_posix_driver}` ->
`nogc_sync_mut/db/dbfs_driver/{stream_ingest,device_commit_owner}` (was
`nogc_async_mut/db/dbfs_driver/__init__`). The second fix: `use
src.os.crypto.sha256` in `tls/{hkdf,key_schedule}` was resolved by tier
prefix search to `nogc_async_mut/src/__init__` (appfw). It names a tree
outside `src/lib`, so it is now an upward import: the two `net -> appfw` rows
go and two upward rows appear. Filing it as unresolved was rejected, because
that hides a real `src/lib -> src/os` dependency.

By re-home, 20 rows from 17 map lines, each admitted on its header's meaning
and measured cumulatively to add no row: `common/process/{observation_v4,
inspection_v1,deadline_v4}` -> io-sffi (the pure observation V4 family,
beside `observation_v1`); `io/process_limit_enforcer` -> io-fs (ulimit
commands for a `process_limits` profile); `io/stdin_command_{contract,
windows,posix}_v1` and `stdin_command_v1` -> host-adapters (the one
host-facing command owner and its platform owners); `daemon_sdk/
distributed_{authority_snapshot,grant_verification}_v2` -> host-adapters
(HostAuthority-private, no MCP code); `storage/{storage_class,
nvme_feature_policy}` -> io-fs (the NVFS storage-class axis);
`io/sqlite_{embedded,sffi,ffi}` -> database-sql (the SQLite-shaped API over
`PureDatabase`); `fiber/io_reactor` -> io-sffi (the
fiber IO completion reactor over `io/native_driver`); `common/io/types` ->
rt-base (the import-free `IoError` contract that async and net hold; it
bites only with the gate fix). The compiler/app deps follow: `app-enterprise`
depends on `std-database-sql` instead of `std-io-sffi`, and `app-bootstrap ->
std-mcp` is gone.

Dropped on review (Fable, 2026-12-11), 25 rows stay: `sosix/network` and
`sosix/secure_temp_dir` -> io-sffi (SOSIX files stay in sosix, 3);
`process/supervisor_v1` and its runner -> diagnostics (process supervision
that consumes the incident contract, 4); `perf/execution_metrics` -> io-sffi
with `io/resource_scope` -> host-adapters (a pure metrics record is not SFFI,
and the second line needs the first, 2); `database/wal_{segmented,
storage_v2}` -> host-adapters (a WAL is a database concept, 4); `tag_query`
-> test-runner (a unit that leaves `src/lib` is not a target, 3); `src/time`
-> rt-base (needs an untested patch, 2); `spm` -> security and
`env_access/model` -> rt-base (by count, 2); `llm/task_skill_selector` ->
spec and `mcp_sdk/core/json` -> encoding (path and content say llm and MCP
SDK, 2); and `compute.spl` + `src/testing/gpu_helpers` -> gpu (3): right by
meaning, but it only passes with `std_archive_root` -> simple-std, and the
unit manifests model the umbrella as the 9 tier-root facades
(`library_unit_std_manifests_spec` fails with a tenth file), so that is a
call for the manifest design, not for a re-home line. Owner calls, not applied (6 rows): SHA-256 into core (5) and
`structural/identity/entity_id` -> encoding (1). Re-reviewed 2026-12-11 and
applied in round 3 (decisions), with the reasons there: supervision ->
diagnostics, the segmented WAL -> host-adapters, `src/time` through a core
clock leaf, `spm` -> security, `llm/task_skill_selector` -> spec, `compute.spl`
and `gpu_helpers` -> gpu with `std_archive_root` in the umbrella, SHA-256 into
core and `entity_id` -> encoding.

Residual 145. By source unit: rt-base 22, io-sffi 18, encoding 18,
core 15, host-adapters 12, net 11, io-fs 9, sosix 8, crypto 6, debug 5,
others 21; 45 rows point at io-sffi, 19 of them at `io_runtime` (the cycle
another change owns). By reason: those 19; 10 rows of units that leave
`src/lib` (5 from debug, 4 into mcp, 1 into test-runner); the 31 dropped or
owner-call rows above (one of them is also an `io_runtime` row); and about
86 real dependencies the lanes left with a reason each. The larger groups:
`windows_primary_connection_admission_v2` (8, an opaque verified capability
whose record holds orchestration and package owners); SOSIX facades and
Windows containment over host owners (8); `structural/parse` scanner
providers that time and dlopen native kernels (7); `sffi/dynlib_exact_admission_v1`
file reads (5); `crypto_accel` sessions over GPU bindings (5); NVFS drivers
over `dbfs_driver` (5); the io HTTP server and WebSocket cores over `http`
(6); `process_ops` dispatch into the process owners (3); and the
path-primitive and `rt_prims` rows the owner said to leave.

**Stage 3 back edges, owner decisions (2026-12-11).** For the back edges the
opt-in Stage 3 closure walk reaches: (1) the `rt_secure_temp_dir_*` crossing
moves into `nogc_sync_mut/io/secure_temp_dir` (std-io-sffi) and
`sosix/secure_temp_dir` keeps its names as facades over it (the sosix file
itself stays in sosix); (2) the path-taking primitives rt-base needs
(`file_exists`, `file_read_bytes`, `host_os`) move into the rt-base leaf
`nogc_sync_mut/rt_path_prims`, re-exported by `io_runtime`; `host_os` maps
the runtime's `rt_platform_name` with no shell fallback; (3) `sffi/admission`
and `dynlib_exact_admission_v1` move up into a unit above crypto, rt-base
keeps only the unchecked loader, and crypto stays one unit (shape pending:
the checked half of `sffi/dynamic` and the rt-base facades that re-export
`tile_aot`/`sffi_signature` move with it).

**Stage 3 back edges, layering rulings (Fable, 2026-12-11).** All three use
direct layering; none adds a registration hook or global mutable state.
Q1, dynamic loading: rt-base keeps the unchecked loader **and** the
exact-digest loader `ExactArtifactDynLib` (it hashes through the runtime
extern `rt_file_hash_sha256` and imports nothing above rt-base). This is a
deliberate deviation from decision (3) above, which kept only the unchecked
loader. The policy is an explicit immutable value passed as a parameter:
`DynLoadPolicyV1 = Unchecked | ExactDigest(sha256_hex)` and
`dynlib_load_by_policy_v1(path, policy)` in `sffi/dynamic` (first consumers:
`DynLoader.ensure_loaded_checked` and `backend_plugin/dynamic_loader`). A
signed load is not a third arm: the signature-verified loader moves to
`sffi/dynamic_signed` (std-security), which verifies the evidence and maps the
sealed image itself through `ExactArtifactDynLib.load_exact_linux` (now
`pub(package)`), not through `ExactDigest` or `dynlib_load_by_policy_v1`.
`sffi/admission`, `dynlib_exact_admission_v1`,
`dynlib_generation_v1`, `sffi_signature` and its two facades, and
`environment_variants/signed_native_publication_v1` move to std-security;
`sffi/tile_aot` moves to std-processing (the two `sffi/__init__` re-exports
are dropped); the three environment-variant callable owners move to
std-host-adapters. Q2, process ops: the process owners
(`group_process_owner`, `linux_process_owner`, `windows_redirected_process`,
`windows_process_owner`, `windows_process_text`) move down to std-io-sffi;
the Windows headroom snapshot moves into the io leaf
`io/windows_memory_headroom_v1` and `sosix/windows_memory_v1` re-exports it.
Q3, resource scope: the import-free `common/process/resource_contract_v1`
(std-io-sffi) holds what `io/resource_scope` produces; `perf/execution_metrics`
re-exports it. With the EnvToolIdentity core leaf the whole-tree back edges go
136 -> 114 with 0 new. Item 7 admission (enforced under the opt-in only):
an unowned file under `src/lib`, `src/compiler` or `src/app` is
`LIBRARY_UNIT_IMPORTER_UNOWNED`; the implicit client unit (test/, examples/,
user code) may not import the unchecked loader `sffi/dynamic` directly
(`std.nogc_sync_mut.sffi.dynamic` or `std.sffi.dynamic`, keyed on the
resolved file) -- `LIBRARY_UNIT_CLIENT_UNCHECKED_LOADER`. The governed roots
are carried by the scope, so with the opt-in off neither rule fires. The
Stage 3 walk (entry `src/app`) has no client importer; 21 test/ files import
the loader directly and would fail if run under the opt-in (spec runs do not
set it). Known limit: the rule keys on the resolved target file, so a client
that takes `std.sffi.{DynLib}` through the facade `sffi/__init__.spl` (which
re-exports `DynLib`, `DynLoader`, `sffi_lib_path`, `sffi_call` from
`sffi/dynamic`) is not caught. Fable decision (2026-12-11): before the
default flip, test/ importers are exempt from
`LIBRARY_UNIT_CLIENT_UNCHECKED_LOADER`, since tests may reach private
surface; today that exemption needs no code because spec runs do not set the
opt-in, and the flip must add it explicitly.
**Stage 1 round 3 (map), 2026-12-11.** Back edges 145 -> 105 on
`release/1.0.0` from map lines, one import line and one new unit; upward
imports stay 59. Each cluster was measured through the real gate, one commit
each. Four rows are relabelled, none is new: `io/file_ops` ->
`sosix/secure_temp_dir`, `io/{tcp,tcp_socket}` -> `sosix/network` and
`composition/provider_generation` -> `contracts/sosix/service_ids_v1` now point
at sosix-base instead of sosix (same importer and module).

- sosix split (-8). Only 14 files of sosix are imported from units below
  host-adapters: the `time`, `entropy`, `network`, `secure_temp_dir`, `fs_v1`,
  `containment_types_v1`, `windows_memory_v1`, `readonly_share_v1` and FreeBSD
  `containment_abi_v1` leaves, `contracts/sosix/service_ids_v1`, both
  `database/atomic`, `io/windows_process_text` and
  `container_policy/darwin_sandbox_policy_v1`. They stay at the old slot as
  the new unit sosix-base. The rest of sosix, the facades over the
  host-adapters owners with `sosix/host`, moves after host-adapters.
  `io/darwin_seatbelt_contain_owner_v1` now imports
  `file_is_regular_no_follow` from `io/file_ops`, where it is defined, rather
  than through the `sosix/host` re-export (otherwise +1 row).
- Vulkan binding (-8). The `gpu/engine2d/sffi_vulkan` binding (owner and its
  three tier facades) and the nogc_sync_mut `sffi_dispatch` loader base it is
  built on go to io-sffi; `crypto_accel/` goes to gpu. The gc_async_mut
  `sffi_dispatch` (probe-driven backend selection over `backend_probe`) and
  its gc_sync_mut facade stay in render2d, so no code split is needed.
- Parse accelerators (-7, and -5 `io_runtime`). The five
  `structural/parse` providers that dlopen and time native or GPU lexing
  kernels go to gpu. This reverses the round 2 review, which kept them in
  encoding.
- NVFS (-5). The NVFS drivers in both nogc tiers, the async
  `DriverInstance`, the mount table, its support and dispatch, and the async
  `fs_driver` facade (11 files) go to database-store.
- `i18n/` -> io-fs (it reads SDN files and the locale) and
  `platform_measurement_observation` -> crypto (a pure sha256 validator that
  only the `platform*` name rule put in io-fs): -3, and -2 `io_runtime`.
- `io/self_exe_ops` + `io/darwin_image_owner` -> io-sffi (-2).

Units 53 -> 54 manifests (`std-sosix-base`). `library_unit_activation_v1_spec`
used `measurement_qualification -> platform_measurement_observation` as its
refused back edge. That edge is now inside crypto, so the spec uses
`container/machine_authority_v1 -> orchestration/host_service_enrollment_proof_v3`,
a true cycle that needs a port design. Compiler/app: 279 back edges and 119
upward imports, both unchanged; the deps file follows the moved files.

net-io (-10, 105 -> 95, separate commit). The `net/` (all four tiers),
`net_server/` and `dns/` (both nogc tiers) socket wrappers over `io/tcp`,
`io/udp` and `io/http_sffi` become the unit net-io, which sits right after
io-sffi; that is 48 files. The rest of net (tls, the tcp codec, websocket,
quic and the others) is protocol code that io imports, and it stays in net,
before io-sffi. Manifests go 54 -> 55. Decision D0 (2026-12-11): keep net-io, no
fold. Folding gives the same -10, and io-sffi is already the largest low unit
(398 files, 287 code modules against the soft cap of 300) and in the Stage 3
bootstrap closure.

**Stage 1 round 3 (decisions), 2026-12-11.** Fable's decisions D1-D17 on the
rows the map lane left, one commit each with the map line and its code edit
together. Back edges 95 -> 54, upward imports stay 59, no row added; every
step was measured through the real gate. Compiler/app: 279 back edges and 119
upward imports, both row-identical; the deps file loses the `std-crypto`
dependencies that were only SHA-256 and `c-driver -> std-sosix-base`, and gains
`c-mdsoc -> std-core` (1049 -> 1028 rows). Manifests stay 55.

- D1, SHA-256 closure -> core (-5). `common/crypto/{sha256,sha256_core,
  word_ops,secure_memory}` move by map, no code change. How the two reference
  ecosystems layer it: Rust's `core`/`alloc`/`std` hold only non-cryptographic
  hashing (`core::hash`, SipHash); SHA-2 is the `sha2` crate, `no_std`, built on
  core integer ops and the `digest` trait crate, with `hmac` generic over
  `digest` and `zeroize` a separate leaf. Ruby's core classes have no SHA;
  `Digest` is a stdlib C extension (`ext/digest`, `digest/sha2`) separate from
  `ext/openssl`, and RubyGems checksums use `Digest::SHA256` without loading
  OpenSSL. The common shape: the digest is a dependency-free leaf below the
  tooling that needs content identity and apart from the keyed/TLS stack; it
  sits outside core there as packaging policy, not layering. Here the
  importers below crypto are content-identity uses (`encoding/font_registry`,
  `lexical_transition_table_v1`, `sffi/tile_aot`, `sffi/admission`,
  `dynlib_exact_admission_v1`), which cannot take a non-cryptographic hash, so
  the digest sits at L0 beside the non-cryptographic family core already holds
  (`hash/{xxh3,gxhash,adler32,djb2}`, `crypto/crc32`). A 4-file `digest` unit
  measures the same and costs a 55th manifest. No `Digest` trait; `hmac`,
  `hkdf`, `pbkdf2`, ed25519, aes, `sha512`, `sha1`, `sha256_simd` and
  `hash_policy_v1` stay in crypto. L0 placement makes the gate enforce the
  `sha2` property: any import these four files add outside core is a back edge.
- D2, `structural/identity/entity_id` -> encoding (-1): the frozen import-free
  id contract sits below the parse contract that holds `SnapshotId`;
  `parse/contracts.spl` imports the leaf directly.
- D3 `kernel_plugin/{generation,status}` -> rt-base (-3, the KPF ABI lifecycle
  contract beside `common/kernel_plugin`); D4 `sosix/network` -> io-sffi (-2,
  io's own socket boundary); D5 `contracts/sosix/service_ids_v1` -> rt-base
  (-1, an ABI id table like `kernel_plugin/ids`); sosix-base is now 12 leaves;
  D6 `cuda/peer` -> io-sffi (-1, a raw driver binding); D7
  `process/supervisor_v1` + runner -> diagnostics (-4, the watchdog half of the
  incident feature); D8 `database/wal_{segmented,storage_v2}` -> host-adapters
  (-4, parameterised by the protected journal backends, no `database/`
  importer); D9 `engine2d/scalar_oracle` -> ui-model (-1, the executable pixel
  formula reference); D12 `src/collections/site_counters` -> diagnostics (-1,
  beside `adaptive_trace_observation`); D14 `llm/task_skill_selector` -> spec
  (-1, a selector over the SPipe knowledge registry); D15 `mcp/session` -> debug
  (-1, the debug-session manager `debug/coordinator` imports; `McpState` rides
  along until mcp leaves `src/lib`); D16 `spm` -> security (-1, the privilege
  RPC carrying `AuthorityToken`); D17 `driver/error` -> io-sffi (-1, the
  contract leaf at its lowest consumer `io/dma`).
- D10, `compute.spl` + `src/testing/gpu_helpers` -> gpu (-3). The archive root
  `std_archive_root.spl` names top-level modules of many units, so it is the
  umbrella's tenth file: the activation reader and the std manifests spec list
  it after the 9 tier-root facades.
- D11, a core leaf `nogc_sync_mut/time_prim.spl` (-3): the three rt_prims
  clock/sleep wrappers move verbatim and rt_prims re-exports them (the
  `hash_prim` recipe), so `src/time` and the timeout decorator need neither io
  nor rt-base. No third wall-clock wrapper. `src/time` sleeps through
  `rt_thread_sleep` (same provider as `spl_thread_sleep` in the C runtime and
  the seed interpreter) behind its own `> 0` guard.
- D13, host-authority cycles. S1 (-4): the distributed operation journal
  family is HostAuthority's ledger (io and orchestration import it, package
  does not) and goes to host-adapters; the two storage-escape fns it took from
  the package task index move to `common/task_runner/storage_escape_v1.spl`,
  re-exported by `index.spl`. S2 (-3): finishes signing step 5; the two
  enrollment importers take the io owners instead of the orchestration aliases
  and go to host-adapters. S3 (-1): the installed-policy codecs go below the
  host observer that decodes them. `library_unit_activation_v1_spec`'s refused
  back edge is now `font_renderer -> skia/feature/shaper/shaper`.
- D13 S4 was **not applied**, 6 rows stay (`windows_primary_connection_admission_v2`
  -> `host_windows_deployment_v2`, `host_helper_request_v1`,
  `host_execution_observation_v2`, `host_execution_intent_v1`,
  `daemon_sdk/operation_dispatch_v2`, `docker_policy_codec_v1`; S1 and S2
  already took its journal and enrollment rows). The split needs the two mint
  fns to be the only constructors of the verified capability. A probe on the
  deployed compiler (`bin/local/simple`, the Rust seed) showed
  `internal_export` to a friend package holds (friend call admitted, non-friend
  import refused with "friend-scoped symbol ... is not visible"), but a
  non-friend module could still build the class directly with a no-op
  `reverify` closure (`run` and `compile` accept it). The pure-Simple HIR
  lowering refuses that constructor only under the opt-in
  `SIMPLE_HIR_ENFORCE_MEMBER_VISIBILITY=1` (`hir_lowering/types.spl`), and the
  seed does not run that check. Today a forged instance still goes through
  `verify_v2` at claim; after the split it would not. Held at integration
  (2026-12-11): S4 stays out until the constructor check runs by default on
  the deployed compiler.

Leave (-7, 95 -> 88, upward 59 -> 58, three commits). 23 files leave
`src/lib` because only apps import them. `notebook/` (12 files, all of unit
lsp) goes to `src/app/notebook/nogc_sync_mut` (compiler/app unit
app-test-runner, beside its earliest importer `gpu_lane`), so lsp and its
manifest go (55 -> 54) and `local_exec -> app.io.mod` is no longer upward.
The seven `debug/remote/exec` adapters and helpers that only notebook
imported, plus `replay/hardware_replay_controller`, go to
`src/app/debug/nogc_sync_mut/remote/{exec,replay}` (-4). `tag_query/` goes
beside its command, to `src/app/tag_query/nogc_sync_mut` (-3, one of them
`io_runtime`). With lsp gone, folding net-io into io-sffi (D0) would leave 53
manifests. The 26 debug, 14 test_runner and 3 `mcp/` files that lib code
imports stay. Compiler/app: 279 back edges and 119 upward imports, unchanged.

Code (-8, four commits). JSON field scanning moves to
`common/json/field_scan.spl` and `ui_test/parse` imports it instead of the MCP
SDK (-1; `mcp_sdk/core/json` keeps its names as delegates). The log
correlation context moves to the import-free leaf `log_context.spl` (unit
async), so the actor scheduler no longer imports the log facade (-1); `std.log`
re-exports every name. The HTTP unit owns the server, WebSocket client, and their public HTTP
facades. Lower units call the client primitives directly. Existing imports of
the server and WebSocket API continue to resolve through the standard library
and application facades. The GC async GPU SFFI facade re-exports probe-based
backend selection from its existing FFI implementation.

**Stage 1 round 3 (integration), 2026-12-11.** Map, decisions, leave and code
together on `release/1.0.0` after the Stage 3 back-edge work above landed
(release at 114): back edges 114 -> 17, upward imports 59 -> 58, 54 manifests,
no row added. Landed second after the `std-web` split (#16117, release
`28410f8781a`): back edges 114 -> 17, upward imports 57 -> 56, 55 manifests. The round's own numbers above (145 -> 105 -> 54 and so on) were
measured before that work; 22 of their rows were removed by both. Where the
two overlapped the Stage 3 ruling stands: `io/windows_process_text` is
std-io-sffi (Q2), not sosix-base, so sosix-base is 11 leaves. Compiler/app:
279 back edges and 119 upward imports, row-identical; deps 1041 -> 1024
(1042 -> 1025 on `28410f8781a`; release's own `app-test` rows from
`capture_receipt_driver` are not baselined here). The
moved notebook and tag_query files bound their byte scans with `byte_len()`
(the text-len baselines are shrink-only, so their five rows could not follow
the files), and `notebook` joins the Stage 2 build-input app dirs. The 17 rows
left: 6 are D13 S4 (held); 5 import `io_runtime` (`font_registry_io`,
`tls/certificate`, `rt_hal/dual_run_ledger`, `sffi/system`,
`composition/provider_publication_owner_v1`; owned by the io_runtime lane);
2 import `io/file_ops` from below (`font_registry_io`, `sffi/package`); 4 are
skia (`font_renderer` 3, `image_decode` -> `svg_render`).

**Moves follow-ups (2026-12-10).** `app/dap/nogc_sync_mut/dap_comm_adapter`
is deleted: after `baremetal/mod` dropped its unused import nothing imports the
file or names `DapCommAdapter`, and its own import (`app.dap.nogc_sync_mut.adapter`)
names a module that does not exist.

**Stage 1 rendering dependencies, 2026-12-11.** The media unit owns SVG
decoding, CPU rasterization, and the pixel, color and geometry types used by
those operations. The UI toolkit owns text shaping and OpenType layout beside
its font renderer. Skia imports both sets of primitives through their existing
module paths. These assignments remove four back edges. The 12 remaining rows
come from Windows admission and file or runtime imports.

**Stage 1 host adapters, 2026-12-14.** The file-system unit owns the hosted C
include reader alongside the common C parser. The I/O boundary owns font
registry reads. The UI toolkit owns the font rasterizer and its reexports.
The security unit owns provider publication beside dynamic library admission.
The graph now has nine backward imports, including six Windows admission
imports still subject to D13 S4. The generated render2d manifest also includes
the four existing glyph and coverage sources omitted by the previous snapshot.

**Stage 1 library back edges, 2026-12-14.** The Windows primary connection
admission and deployment owners now share the container unit with machine
authority and observation. The host-adapters unit owns enrollment, private
metadata, private receipts and local authority policy alongside the durable
journal records and Docker policy codec. Deployment still validates the
current journal root on each use. This resolves the D13 dependency without
introducing the proposed capability constructor or changing module paths.

The library graph reports zero backward imports across 9,495 files. The 55
upward imports remain separately tracked. Activation tests exercise both the
container deployment import and refusal of an undeclared core-to-crypto
import. Full activation and bootstrap memory measurements remain in TODO 1216.

**Packaging activated manifests, 2026-12-14.** A listed unit carries its
project source paths in two coordinate systems derived from the same SDN
document. The planner uses workspace-relative `sources`. The partitioner
enumerates manifest-relative `source_entries` so that an in-memory activation
cannot silently switch back to the inactive manifest on disk. Callers that
construct a listed manifest directly must provide both lists. Directory
units keep both lists empty. Filesystem checks still reject missing entries
and respect nested manifests during enumeration.

The partitioner preserves unit-relative byte ordering before converting
paths to workspace coordinates. Generated lists are usually nearly sorted.
Insertion sort handles short displacements and switches to canonical heap
sort after a linear number of shifts, preserving worst-case O(n log n)
comparison complexity.

### Linux activation memory qualification

From a dedicated clean checkout, run
`sh scripts/check/check-library-activation-memory.shs ADMISSION_ENV NEW_DIRECTORY`.
Use the normal host Stage 2 receipt at
`stage3/<linux-triple>/stage2-admitted/admission.env`. The gate checks the
producer and its source snapshot before and after the run. The direct
interpreter must report each of the 16 examples in order and persist a
matching tally. All examples run together under a fresh 6 GiB cgroup with
swap disabled. Missing limits, OOM events, and process failures invalidate
the run.

Keep the complete evidence directory. Only a successful run publishes
`qualification.sdn`. Its checksum list covers the log, tally, memory peak,
event counters, fixture hashes and admission evidence. A separate capped
release bootstrap is still required for TODO 1216.
