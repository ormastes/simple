# Bare `export NAME` in std `__init__.spl` files binds nothing when the sibling only re-exports NAME (2026-12-22)

- **Status:** fixed. **Severity:** P3. **Tree:** `release/1.0.0`. **Evidence:** P1-seed (`bin/simple` is the Rust seed), aarch64-linux + linux_x86_64. The self-hosted compiler was not tested.
- **Fixed so far:** `src/lib/nogc_sync_mut/io/__init__.spl` (the `std.io` module). Regression spec: `test/01_unit/lib/io/std_io_init_facade_reexport_spec.spl`.

## Defect

For a bare `export NAME` in an `__init__.spl`, the seed loads only sibling files whose text looks like it declares a requested name (`sibling_might_define_requested_names`, sibling preload in `module_loader.rs`), and then takes the names those siblings export. A sibling that only re-exports is therefore skipped, nothing is bound and nothing is reported. A re-exported name does bind if the same sibling is loaded because it declares another requested name. That is why 19 files with the same text pattern had no unbound name: `gc_async_mut/sanitizer/mod.spl` declares and exports `san_enable_all` and also exports the imported `asan_*` names, while `nogc_async_mut/sanitizer/mod.spl` has no `export` line at all. The other 21 files were not examined one by one. A caller then works by luck while one definition of NAME is loaded, and fails as soon as two are:

`semantic: ambiguous call to 'time_now_unix_micros': 2 co-compiled definitions (...) and '<entry>' neither defines nor imports it`

Moving an implementation behind a re-export facade therefore breaks callers silently. That happened to `std.io` on 2026-12-06.

## Remaining files: 22, with 509 unbound names

One-line imports of an unbound name were counted by text match. None use these full module paths. Through the short path there are at most 6 files: `std.database` (2), `std.gpu` (2), `std.cache` (1) and `std.mem_tracker` (1). It was not checked which directory each short path resolves to. Multi-line imports were not counted. So the present impact is small; the risk is the next implementation that moves behind a facade.

| File | Unbound names |
|---|---|
| `src/lib/nogc_async_mut/database/__init__.spl` | 68 |
| `src/lib/nogc_sync_mut/sanitizer/__init__.spl` | 64 |
| `src/lib/nogc_async_mut/sanitizer/__init__.spl` | 64 |
| `src/lib/nogc_sync_mut/ffi/__init__.spl` | 49 |
| `src/lib/nogc_async_mut/sffi/__init__.spl` | 48 |
| `src/lib/nogc_sync_mut/__init__.spl` | 33 |
| `src/lib/nogc_async_mut/cache/__init__.spl` | 33 |
| `src/lib/nogc_async_mut/__init__.spl` | 22 |
| `src/lib/nogc_sync_mut/mem_tracker/__init__.spl` | 20 |
| `src/lib/nogc_async_mut/gpu_runtime/__init__.spl` | 18 |
| `src/lib/nogc_sync_mut/src/__init__.spl` | 17 |
| `src/lib/nogc_sync_mut/database/__init__.spl` | 14 |
| `src/lib/nogc_async_mut_noalloc/__init__.spl` | 10 |
| `src/lib/nogc_async_mut/hooks/__init__.spl` | 10 |
| `src/lib/nogc_sync_mut/env/__init__.spl` | 9 |
| `src/lib/nogc_async_mut/env/__init__.spl` | 8 |
| `src/lib/nogc_async_mut/qemu/__init__.spl` | 7 |
| `src/lib/gc_async_mut/slang/__init__.spl` | 6 |
| `src/lib/nogc_async_mut/gpu/__init__.spl` | 5 |
| `src/lib/nogc_sync_mut/oauth/__init__.spl` | 2 |
| `src/lib/nogc_sync_mut/terminal/__init__.spl` | 1 |
| `src/lib/nogc_sync_mut/src/testing/mock/__init__.spl` | 1 |

Not in the count:
- 7 more files have the same source pattern (205 names) but are shadowed by a `<dir>.spl` file, so the import never reaches them: `gc_async_mut/{gpu,io,net,spec}`, `nogc_async_mut/{net,spec}`, `nogc_sync_mut/net`.
- 2 files could not be probed because the module fails to load first (`SPL-PAT-001`, `Some(_)` matched against an Array): `gc_async_mut/src/exp` and `nogc_async_mut/src/exp`.
- 1,229 bare-exported names in `src/lib/**/__init__.spl` are neither declared nor imported by any sibling the scan could see. 74 of them are in the `std.io` file, for example the `audio_*` and `password_*` names. They look like dead exports. This is a text scan only and was not probed.

## Method

1. Text scan of all 738 `src/lib/**/__init__.spl`: bare-exported names with no declaration in a sibling file, but with a `use` of that name in one.
2. For each file with a hit, run a program that imports those names, with `SIMPLE_DEBUG_DUPDISPATCH=1 SIMPLE_EXECUTION_MODE=interpret`. A name is unbound when no `[bind] importer=<that __init__.spl> local=NAME` line appears. The probe was checked on `std.io` before and after its fix.

Related: `actor_facade_bare_export_loads_second_module_copy_2026-12-01` (closed) changed the same sibling preload in the seed, to reuse a sibling that is already loaded.

## Fix

Per file: replace the bare export with `export use <owner module>.{names}`. Check existing importers before and after, because a name that starts to bind can change which definition is called. A better general fix is in the seed: follow a sibling's re-export when binding a bare export, or report an export that binds nothing.

### 2026-12-27 Wave 2C-9 progress

- Implemented the general Rust seed fix (`source_sha=3bf75a77d5fb0933f5a51a44a3a37ab1062858b5`, rebuilt seed SHA-256 `586f409f94ab6dc63875951e0f36a477ad76280581c541c0ddcce0bf13fab590`) in `src/compiler_rust/compiler/src/interpreter_module/module_loader.rs` (`source_reexports_any_name`) and `src/compiler_rust/compiler/src/pipeline/module_loader.rs` (`package_bare_export_definers`).
- Verified live on `std.nogc_sync_mut.mem_tracker` and `std.nogc_async_mut.database` (both interpreter and Cranelift JIT) plus Rust unit tests.
- Remaining stdlib-side blocker outside `src/compiler_rust/**`: `src/lib/nogc_sync_mut/sanitizer/mod.spl` and `src/lib/nogc_async_mut/sanitizer/mod.spl` have empty `# Re-exports:` sections with zero `export` lines (128 names), so this shard remains honestly `open` until the stdlib `src/lib/**` files add their missing `export` lines.

### 2026-12-27 Wave 4O completion

- Restored all 7 missing `export` lines in `src/lib/nogc_sync_mut/sanitizer/mod.spl` and `src/lib/nogc_async_mut/sanitizer/mod.spl` matching `src/lib/gc_async_mut/sanitizer/mod.spl` (`source_sha=8e457f3e598e89d2fcda12264a57eea126d3fea5`).
- Verified `SIMPLE_DEBUG_DUPDISPATCH=1 SIMPLE_EXECUTION_MODE=interpret` bind traces for both `nogc_sync_mut/sanitizer/__init__.spl` and `nogc_async_mut/sanitizer/__init__.spl`.
- Extended and verified `test/01_unit/bugs/std_init_bare_export_reexport_repro_spec.spl` (2/2 PASS interp + jit) and `test/01_unit/bugs/std_init_bare_export_reexport_prevention_spec.spl` (2/2 PASS interp + jit) on seed `586f409f94ab6dc63875951e0f36a477ad76280581c541c0ddcce0bf13fab590`.
- Status updated to `fixed` with V2 evidence in `doc/08_tracking/evidence/wave4o_seed_followups_2026-12-27.md`.
