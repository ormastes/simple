# Wave 2A Evidence Report — HIR Closure Field-Guard Fix (`#1222`), Circular `export use` Binding Fix & D3D12 Portable Verification (`#297`, `#500`) (2026-12-19)

## 1. Environment & Tooling Provenance

- **Branch / Worktree**: `work/rel100-carbon-w2a-20261219` (`/home/yoon/dev/wt-rel100-carbon/w2a`, based on `origin/release/1.0.0` `0c09dc4b75b`)
- **Host / Environment ID**: `linux_aarch64_gb10` (Linux aarch64)
- **Scratch Directory**: `TMPDIR=/home/yoon/dev/wt-rel100-carbon/tmp` (`/dev/shm` unused)
- **Rebuilt Rust Seed Binary**:
  - Path: `/home/yoon/dev/wt-rel100-carbon/cargo-target-w1c/bootstrap/simple`
  - `artifact_digest`: `c5c106ccbc9713b42eae4bc49d45678c3dca7bf89cf011b40e7d98d608871b23`

---

## 2. Target Summary & Outcomes (3 TODOs)

| TODO ID | Area | New Status | Disposition / Policy | Summary |
|---|---|---|---|---|
| `1222` | `compiler` | `closed` | `completed` | Closed remaining `#1222` closure field-mutation E1003 gap in `stmt_lowering.rs` (`collect_place_invalidating_calls_expr`, branch-isolated `if`/`elif`/`match` clearing, block-scope `presence_guarded_places` truncate, loop-body invalidation) + `module_lowering/{mod,function}.rs` (`expr_any`); added 12 positive/negative cases in `option_generic_payload_tests.rs`. Verified: `option_generic` **8/8 PASS**, `hir::lower::tests` **644/644 PASS**, live seed E1003 probe (`probe_1222.spl`) rejected as expected. |
| `297` | `gpu` | already `closed` upstream | `completed` (upstream; ARM64 cross-check PASS) | Already closed upstream by PR #18531 (`ca5c913c075`) & Windows Intel UHD 770 verification (`goal_win_w2_d3d12_297_500_2026-12-19.md`); untouched in `todo_db.sdn`. Fixed circular `export use` poisoning of selective function imports in `evaluation_helpers.rs` (`function_module_owner(def)`) and exported `pub fn vulkan_available()` in `backend_vulkan.spl` so `gpu_provider_probes_spec.spl` passes **7/7** on ARM64 Linux too (`d3d12_core_selfcheck` clang `-Wall -Wextra -Werror` exit 0 SKIP, `d3d12_provider_probe_spec` **4/4 PASS** (1 skipped), `gpu_provider_conformance_spec` **9/9 PASS**). |
| `500` | `gpu` | already `closed` upstream | `completed` (upstream; ARM64 cross-check PASS) | Already closed upstream by PR #18531 (`ca5c913c075`) & Windows Intel UHD 770 verification; untouched in `todo_db.sdn`. Portable ARM64 Linux cross-check `cuda_drawing_translation_spec.spl` verified **5/5 PASS** on rebuilt seed `8e7e9614...`. |

---

## 3. Code & Test Changes

- `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` — Replaced `method_call_receiver_roots` with `collect_place_invalidating_calls_expr` / `find_place_invalidating_calls_in_{node,expr}` covering local closures, nested `fn`, callback parameters, indirect callables, and passed receiver roots (`reset(self)`) while exempting zero-arg `.is_some()`/`.is_none()`; added block-scope `presence_guarded_places` depth truncation, `merge_branch_survivors` branch-isolated survival for `if`/`elif`/`match` (preserving in-branch assignments and branch-local `fn` invalidations), post-push condition/fallthrough invalidation (`lower_guarded_block`, `lower_presence_only_block`, `clear_newly_added_places_for_if_fallthrough`), and loop-body invalidation including loop-local `fn`/`val` names (`collect_declared_local_names`).
- `src/compiler_rust/compiler/src/hir/lower/module_lowering/function.rs` & `mod.rs` — Exposed `pub(crate) fn expr_any` for `AstProbe` condition inspection.
- `src/compiler_rust/compiler/src/hir/lower/tests/option_generic_payload_tests.rs` — Expanded `generic_option_field_guard_ends_at_closure_and_passed_root_calls` covering closures, nested `fn`s, callbacks, passed roots, branch assignments in `if`/`match`, branch-local & loop-local `fn`s, post-guard `elif`/`else`/compound-condition invalidation, and sibling `.is_some()` preservation.
- `src/compiler_rust/compiler/src/interpreter_module/module_evaluator/evaluation_helpers.rs` — In `ImportTarget::Group`, bind `Value::Function { name, def, .. }` imports directly to `(decl_owner, name.clone())` via `function_module_owner(def)` so circular `export use m.*` layers never overwrite an explicit selective import's declaring module.
- `src/compiler_rust/compiler/src/interpreter_call/mod.rs` — Added unit test `selective_import_uses_declaring_owner_when_exporter_has_circular_glob`.
- `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl` — Exported `pub fn vulkan_available() -> bool:` with `@allow(primitive_api)`.

---

## 4. Verification Results

- `cargo test -p simple-compiler --lib option_generic`: **8 passed; 0 failed**
- `cargo test -p simple-compiler --lib hir::lower::tests`: **644 passed; 0 failed**
- `cargo test -p simple-compiler --lib interpreter_call`: **76 passed; 0 failed**
- `cargo build --profile bootstrap --bin simple`: **PASS** (`sha256: c5c106ccbc9713b42eae4bc49d45678c3dca7bf89cf011b40e7d98d608871b23`)
- Live seed `#1222` probe (`$TMPDIR/probe_1222.spl`): rejected with `error[E1003] type mismatch: Holder.get is declared to return its generic parameter but returns an optional (T?)`
- `clang -Wall -Wextra -Werror src/runtime/runtime_d3d12_core.c src/runtime/test/d3d12_core_selfcheck.c -o $TMPDIR/d3d12_core_selfcheck && $TMPDIR/d3d12_core_selfcheck`: **PASS** (`EXIT=0`, `SKIP d3d12_core_selfcheck: no D3D12 hardware device`)
- `test/01_unit/lib/gc_async_mut/gpu/engine2d/d3d12_provider_probe_spec.spl`: **4 total, 4 passed, 0 failed, 1 skipped**
- `test/01_unit/lib/gc_async_mut/gpu/engine2d/gpu_provider_probes_spec.spl`: **7 total, 7 passed, 0 failed**
- `test/01_unit/lib/common/gpu/engine2d/gpu_provider_conformance_spec.spl`: **9 total, 9 passed, 0 failed**
- `test/01_unit/lib/gc_async_mut/processing/cuda_drawing_translation_spec.spl`: **5 total, 5 passed, 0 failed**
