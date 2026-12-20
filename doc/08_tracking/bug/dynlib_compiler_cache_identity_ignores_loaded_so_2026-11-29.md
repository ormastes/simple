# Dynlib compiler cache identity ignored the loaded libsimple-*.so

- Status: fixed (identity); audit of other self-spawn/self-identity sites below
- Severity: P1 (cache correctness) for any `--link-mode=dynlib` producer
- Found: 2026-11-29, audit beside
  `p3_dynlib_stage3_unpinnable_runpath_blocks_p3b_hir_shards_2026-11-29.md`
- Component: `src/compiler/80.driver/driver_build/incremental.spl`
  (`native_build_identity_for_tree_rule_v1`, `native_build_frontend_identity`)

## Defect

A Phase 3 dynlib compiler is a thin exe (`build/phase3-a/simple`, 2.4 MB) with
RUNPATH `$ORIGIN:$ORIGIN/lib` and DT_NEEDED
`libsimple-{app,compiler,compiler-common,std}.so` (38 MB). Every cache producer
identity hashed only the exe (`native_build_compiler_executable_hash`). A
rebuilt `libsimple-compiler.so` under a byte-identical thin exe kept the same
`exe=` term. In a linked worker (`tree_is_producer` false) that term is the only
binding to compiler code, so stale objects/HIR/.fpc were admissible.

## Fix

`native_build_dynlib_closure_term_v1` reads `/proc/self/maps`, takes every
mapped `libsimple*` library (what ld.so actually loaded, so LD_LIBRARY_PATH is
honoured), and folds the sha256 of sorted `basename|digest` rows into the
composed identity as `<exe>+dynlibs:<digest>`. Raw exe-hash comparisons against
external receipts are unchanged. No libsimple mapping gives the old string byte
for byte, so one-binary and seed compilers keep their caches. An unreadable
maps file, an unhashable library, or a ` (deleted)` mapping makes the identity
uncacheable (fail closed). Per-process memo; hashing the 38 MB set cost 0.02 s
hot. Spec: `test/01_unit/compiler/driver/native_cache_dynlib_closure_identity_spec.spl`.

Open: `build-phase3-phase4.sh` standalone P3b checks `--p3a-sha256` (thin exe
bytes) at :835/:853 but not the `$ORIGIN` libraries, so a `.so` swapped during
the build goes unnoticed. The script is sha-pinned by
`fast-verify-bootstrap-scripts.shs`; the additive lib pin needs an
owner-reviewed re-pin and is left as a follow-up.

## Audit (dynlib compiler = thin exe + `$ORIGIN` libs)

| Site | What it does with the exe | Dynlib verdict |
|---|---|---|
| `src/app/cli/worker_hir_owner_v1.spl:367,476` `OwnedExecutablePin.pin` | memfd-pins exe for HIR shards | BROKEN (owned by the rt-pin fix, not here) |
| `src/compiler/80.driver/parser_external_inspection_process_v1.spl:58` | takes an `OwnedExecutablePin` | same refusal as HIR if pinned with a dynlib exe; reported, not fixed |
| `src/app/cli/native_build_main.spl:1001,1507` MIR shard workers | `process_spawn_async(simple_bin)` plain exec | OK: kernel exec, ld.so resolves `$ORIGIN` from the real path |
| `native_build_main.spl:2339` per-file batch children (`SIMPLE_FILE_WORKER_*`) | `process_spawn_async(self_exe())` | OK (same as above) |
| `native_build_main.spl:172` `self_exe` | argv0 then `readlink -f /proc/pid/exe` | OK for exec; under a memfd launch argv0 is the only real path |
| `driver_build/native_mir_fork_v1.spl:~515` `SIMPLE_MIR_FORK_WORKERS` | `fork()`, no exec | OK: children inherit mapped libs and memos |
| `driver_build/native_codegen_pool_v1.spl:436`, `parallel.spl` | spawn shell/tool commands | OK: not the compiler image |
| `70.backend/linker/linker_wrapper_helpers.spl:211` `find_runtime_lib_dir` | `SIMPLE_RUNTIME_PATH`/strict root | OK: not exe-relative |
| `linker_wrapper_helpers.spl:160` `find_runtime_binary` | copies `bin/simple` as SMFE host | WEAK: a dynlib `bin/simple` is copied without its libs; not a bootstrap path |
| `incremental.spl` producer + frontend identity | `exe=` term | FIXED here |
| `driver_hir_managed_runtime_selection_v1.spl:78,102`, `driver_hir_archive_authority_v1.spl:78` | raw exe hash vs recorded producer digest | WEAK: receipts name the thin exe only; the caches they gate now carry the closure term |
| `driver_riscv_gen2_product.spl:158`, `backend_vhdl/.../driver_vhdl_artifact_build.spl:145` | raw exe hash recorded in product metadata | WEAK (provenance only) |
| `app/bootstrap_builder/parser_qualification_parent_cache.spl:39` | expects `frontend-exe=<parent exe digest>` | dynlib parent cache now rejected (fail closed, perf only) |
| `build/phase3-a/simple.link-receipt` `output-sha256` | thin exe bytes only | WEAK: libs not in the receipt |
| `scripts/bootstrap/build-phase3-phase4.sh:835/853` | `--p3a-sha256` exe digest | WEAK: libs not pinned (protected script; follow-up above) |
| `src/lib/common/provenance/stage4_compiler_provenance.spl:27` full-CLI relink / Stage 4 | records `parent_compiler_sha256` | WEAK: a dynlib parent is recorded by thin exe only |
| macOS/FreeBSD without procfs | closure term is `""` | WEAK: identity falls back to exe-only, as before |
