# lib Layer Expert

## Role

Maintain process knowledge for the `lib` layer: owned source, architecture links, expected tests, and boundary rules. Use this skill when a task changes `src/lib` or depends on its public behavior.

## Pipeline Links

- [research](../skill_command/skills/pipe/research/skill.md)
- [design](../skill_command/skills/pipe/design/skill.md)
- [impl](../skill_command/skills/pipe/impl/skill.md)
- [verify](../skill_command/skills/pipe/verify/skill.md)
- [release](../skill_command/skills/pipe/release/skill.md)

## Layer Links

- [Source](../../../src/lib/)
- [Architecture index](../../04_architecture/README.md)
- [Architecture modules](../../04_architecture/architecture_modules.md)
- [Design docs](../../05_design/)
- [Specs](../../06_spec/)

## Update Rule

When project work changes this layer's public contract, source ownership, tests, architecture, or verification requirements, update this skill with current links and handoff notes.

## SciLib Handoff

SciLib's public typed-array and linear-algebra contract is documented in
`doc/07_guide/lib/scilib/scilib_ndarray_linalg_guide.md`; its active port
handoff is `doc/03_plan/lib/scilib/ports/scilib_port_remaining_agents.md`.
Use the feature expert at `doc/00_llm_process/feature_expert/scilib_port/skill.md`
for layer ownership, wrapper-boundary rules, and scenario evidence.

Template: [layer_skill.md](../../template/layer_skill.md)

## Session update 2026-09-19 — one-liners

- Host file mapping moved under SOSIX as two ops (`sosix_file_map` ACTUAL
  access, `sosix_file_map_prefetch` CACHING; Windows prefetch is a no-op):
  `doc/00_llm_process/feature_expert/sosix_runtime_unification/skill.md`
  § "Ownership and paths" (File mapping row). `std.io.file_ops.file_mmap` is
  gone; the core-C lane now defines `rt_mmap` statically.

## Session update 2026-09-11 — one-liners

- CPU<->GPU boundary fix campaign (Engine2D Vulkan rect batching, route-key
  re-arm, mid-frame fences): `doc/00_llm_process/feature_expert/gpu_offload_check/skill.md`
  § "2026-09-11 — CPU<->GPU boundary fix campaign (rect batch, F1/F2)".
- CEF-backed Chrome dynlib render module (Vulkan-composited offscreen
  Chromium): `doc/00_llm_process/feature_expert/chrome_dynlib/skill.md`.
- R1 root cause + typed-upload opt-in (Vulkan bind-after-readback):
  `doc/00_llm_process/feature_expert/gpu_offload_check/skill.md` § "R1 round 2".
- Interpreter `&mut` extern out-slot writeback fix: no interpreter layer_expert
  page exists yet — see `doc/08_tracking/bug/interpreter_refmut_extern_out_slots_never_written_back_2026-09-11.md`
  directly.

## Session update 2026-09-06 — silent-rewind merges

`src/lib` shares append-only registry/manifest files with several parallel
lanes, so it is exposed to the stale-snapshot merge class that deleted landed
work in four PRs on 2026-09-06 without producing a single conflict. The
detection recipe (`git diff origin/main..HEAD -- <shared meta file> |
grep -c '^-[^-]'` must be `0`) and the caveats are on the
[app layer expert](../app/skill.md) § Session update 2026-09-06.

## Memo/cache keys must name every input (2026-09-14)

`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core.spl`
carries a style-cascade memo whose comment asserts the computed style is "a
deterministic function of (parent inherited identity, tag, presentational
decls)" plus em_base, writing mode and the accumulated author declarations —
"so those six inputs are the whole key". That claim is a maintenance contract,
not a description: the moment a new UA rule read the ANCESTOR chain, the
invariant broke and the cache served a stale style to the second node with the
same tag. The failure was silent and partial — `ol`-in-`ul` worked, `ul`-in-`ul`
did not — which is the worst shape to debug, because the fix looks half-applied
rather than mis-cached.

Rule for this layer: when adding an input to a memoised computation, add it to
the key in the same edit, and pin it with a spec whose fixture actually
activates the cache (here the memo only runs when some author rule matches, so
a bare-UA fixture would have passed without the key change and guarded
nothing). Sabotage the key term on its own and confirm the spec reds — a
"simplification" of a cache key otherwise reads as a free cleanup.

See `doc/08_tracking/bug/web_layout_vertical_drift_accumulates_16px_per_construct_2026-09-14.md`.

## Session update 2026-10-09 — string_core search loops

`str_index_of` and `str_replace_all` now jump with `text.index_of(sub, start)`
(native `rt_text_find`) like `str_split`; the old `s[i:i + n] == sub` loops
allocated a substring per input byte and made every typed-`text`
`contains`/`replace` on the native lanes ~100x slower than the runtime worker
(SCV cold init, `doc/08_tracking/bug/stage2_scv_cold_init_str_contains_per_byte_slice_2026-10-09.md`).
Rule: never scan `text` byte-by-byte with slices in this layer; use the
native search and slice once per match. Specs: `string_core_{ops,basic_coverage,advanced_coverage}_spec`.

## Native test-runner capture limit visibility (2026-10-30)

`TEST_OUTPUT_CAPTURE_BYTES` is shared across runner, doctest, lifecycle, and
process-tracker modules and is exported by the test-runner facade. Its defining
declaration must also be public for native imported-static code generation.
The limit remains 4 MiB; keep rejection of genuinely private statics intact.
The native import fixture is
`test/fixtures/test_runner/native_output_capture_limit.spl`; failure and
validation evidence are recorded in
`doc/08_tracking/bug/test_runner_capture_limit_visibility_2026_10_30.md`.
A compiled fixture is not evidence that native SSpec or HAL/SOSIX suites ran.

## `std.io_runtime` facade imports (2026-11-22)

- Tier-less `use std.io_runtime` binds to the ROOT facade
  `src/lib/io_runtime.spl` (direct `lib/` path wins before the tier search,
  `src/compiler/99.loader/module_resolver/resolution.spl`). Its export list is
  explicit; no tier variant fills the gap. An unlisted name is an HIR
  `unresolved name` at native-build even though `compile --format=smf` only
  warns (`[hir-reexport-chase-unresolved] facade=lib.io_runtime ...`).
- Import unlisted names from their owner: `cpu_count_checked` from
  `std.nogc_sync_mut.io.sysinfo_ops`, `dir_list` from `.io.dir_ops`,
  `file_read_text` from `.io.file_ops` (PRs #10770, #10777).
- Guard: `scripts/check/check-io-runtime-facade-imports.shs` (bootstrap-tier
  advisory, fatal selftest, fixtures `test/fixtures/io_runtime/`). Scans
  `src/` + `examples/`, not `test/`. Record:
  `doc/08_tracking/bug/io_runtime_facade_unexported_import_hir_unresolved_2026-11-22.md`.

## Engine3D backends: trait methods live in the primary impl (2026-11-22)

A plain `impl Backend:` block in a sibling `backend_*_ext.spl` is never
imported, so trait-required methods placed there do not attach and the backend
fails `RenderBackend3D` checking. Required methods belong in
`impl RenderBackend3D for <Backend>` in `backend_<name>.spl`; the `_ext.spl`
files of the emulated backends are re-exports only. `RocmBackend3D` and
`CudaBackend3D` are software rasterizers with `emu_*` fallbacks, not GPU
dispatch: a passing spec there is interpreter evidence, never GPU evidence.
ROCm coverage of all 26 former extension methods:
`test/01_unit/lib/gpu/engine3d/backend_rocm_ext_methods_spec.spl`; record:
`doc/08_tracking/bug/engine3d_ext_impl_blocks_never_imported_2026-07-02.md`.

## Container shared immutable store (2026-11-26)

`std.nogc_sync_mut.storage.immutable_store_v1` (file I/O, so not in `common/`)
over pure `std.common.hash.hash_policy_v1` and `std.common.storage.object_record_v1`.
Root CAS truth is the never-deleted `roots/<name>.g<N>.claim` chain
(`immutable_store_v1_root_head`); `roots/<name>.sdn` is a cache. Pins are
append-only dirs `pins/<id>/owner` + `pins/<id>/refs/<key>`; GC is list-first
with re-check/restore. Also `storage_view_v1` and `scv_adapter_v1` (opt-in via
`scv store-init`). Details:
`doc/00_llm_process/feature_expert/simple_container_store/skill.md`.

## Native retention of boxed returns in per-file loops (2026-12-01)

- Native runtimes (C and Rust) never reclaim boxed returns or string temporaries outside a transient scope. A `Result<Struct, _>` stat costs ~260 B retained per call, and a 3-part interpolated line costs ~1.1 KB. The interpreter frees them, so `simple test` cannot show the cost. Measure natively with `test/05_perf/io/stat_walk_rss_probe.spl`.
- For hot walks, stat through `descriptor_stat_snapshot_into_v1` with one buffer per walk (0-4 B/call), and use transient scopes per file for string work.
- The seed interpreter has no `rt_fd_stat_snapshot_v1` extern, so a filled-buffer stat cannot run under `<seed> test`.
- Evidence: `doc/08_tracking/bug/spl_fp_memo_parse_fails_only_in_stage2_compiler_2026-11-30.md`, RSS section.

## `std.common.parser` (pure AST) lexing and Let mutability (2026-12-11)

- `src/lib/common/parser/` is imported as `std.parser.{lexer,ast,parser}` (strace: the worktree's `src/lib/common/parser/*.spl` are the files opened). It is not `std.pure` (`src/lib/gc_async_mut/pure/`), which is a separate copy with its own `Stmt.Let`.
- Numbers mirror the compiler's `scan_number` (`src/compiler/10.frontend/core/lexer_struct.spl`): `_` separators, `0x`/`0b`/`0o`, a bad binary/octal digit consumes the run and becomes one `TokenKind.Error`, and `.` is a fraction only before a digit (`1.foo` is `Field(Int(1), foo)`). A type suffix (`10u64`) and a value outside i64 are explicit errors. The pure AST has no suffix slot.
- `and`/`or`/`not` are keywords (still valid member names after `.`: `a.or(b)`, `x.not()`), with precedence or > and > not > comparison (`parse_logical_not`). `pub` is a keyword whose statement form is an explicit `ParseError`: `Stmt` has no visibility slot.
- `Stmt.Let(LetKind, name, type, init)` records `val`/`var` as `LetKind.Val`/`LetKind.Var`. **Trap:** a stale 3-field pattern `Stmt.Let(n, _, _)` against the 4-field variant compiles with no arity error. On the seed JIT (`run` of a script with `main`) it matches by prefix and MISBINDS: `n` gets the first field, the `LetKind`. The interpreter (the `test` lane) does not match it, and traps "match statement exhausted" when no wildcard arm follows. Update every consumer when a variant's arity changes (bug seed_stale_arity_enum_pattern_silently_unmatched_2026-12-11, P1). app.interpreter `convert_let_statement` maps `LetKind` to `LetBinding.mutable`.
- Specs: `test/01_unit/lib/common/parser/common_parser_{reported_defects,lexical_contract}_spec.spl` render the AST to text, so matches stay one level deep (the seed run lane misses nested cross-module enum patterns).
