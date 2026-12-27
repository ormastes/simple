# Lane W4-STDLIB-PRIV-IMPORT-BORROW-P2 Evidence Receipt (2026-12-27)

- **Lane:** `W4-STDLIB-PRIV-IMPORT-BORROW-P2`
- **Branch:** `work/rel100-w4-privimp-borrow-p2-20261227` (rebased onto `origin/release/1.0.0` @ `bdc024acfc`)
- **Host / Environment:** `linux_x86_64`
- **Scope:** Audit, fix, and verify 2 Linux/Common P2 bugs from their canonical shards (`doc/08_tracking/bug/db/*.sdn`) plus 1 confirmed pre-existing MIR visibility regression (`text_map_without` in `src/compiler/50.mir/mir_lowering_types.spl:1908`), without directly editing `doc/08_tracking/bug/bug_db.sdn` or `doc/08_tracking/bug/db/*.sdn` (single-writer rule):
  1. `private_stdlib_imports_refused_outside_baseline_checkout_2026-12-23` (`src/compiler_rust/compiler/src/interpreter_module/module_loader.rs`)
  2. `resource_borrow_runtime_pinning_missing_2026-12-25` (`src/compiler/55.borrow/borrow_check/mod.spl`)
  3. Pre-existing visibility regression: `text_map_without` in `src/compiler/50.mir/mir_lowering_types.spl:1908`
- **Tooling:**
  - Seed interpreter / unit spec harness: `SIMPLE_LIB=src /home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple test --mode=interpreter --no-db`
- **Source / Config Edits Made in This PR:**
  - `src/compiler/50.mir/mir_lowering_types.spl`: marked `text_map_without` as `pub fn` with `@allow(primitive_api)` (matching sibling helpers `mir_type_map_without` and `i64_map_without`).
  - `config/build/carbon_lib_packs.sdn` (+ resealed `.csm`, superseded `.csm` deleted): bumped `compiler_mir` minor/ABI version `2.189.0` (`2`, `189`) -> `2.190.0` (`2`, `190`) for the public interface addition.
  - `doc/08_tracking/evidence/w4_privimp_borrow_p2_2026-12-27.md`: this evidence receipt.
  - No edits to `doc/08_tracking/bug/bug_db.sdn` or `doc/08_tracking/bug/db/*.sdn`.

---

## Summary Table

| Item / Bug ID | Audit Finding on `release/1.0.0` | Code Fixed in This PR | Remaining Blocker | Recommended Disposition |
|---|---|---|---|---|
| `private_stdlib_imports_refused_outside_baseline_checkout_2026-12-23` | **Already `fixed`** in canonical shard (`8a33767d01`, 2026-12-27 Wave 3A). Both Rust seed (`module_loader.rs:1261-1309`) and self-hosted HIR (`module_import_resolution.spl:373-425`) resolve `private_import_package_root` for installed packages without `.git` (restricted to package `src/` and `examples/`), all installers (including Windows NSIS via `99a3dfd9c3`) ship `scripts/check/private_import_baseline.txt`, and Wave 3A verified Engine2D import on unpacked `rc.86`. Re-verified both existing installed-package unit specs (**8/8 PASS**). | None needed (already fixed & closed in shard) | None | **`CLOSE`** (already `fixed` in canonical shard `8a33767d01`; re-verified clean) |
| `resource_borrow_runtime_pinning_missing_2026-12-25` | **Confirmed open post-1.0.0 design residual** (`P2`, `open`, blocker `blk_vps2d_design`). Explicit **2026-12-23 owner decision (Fable decision 6)** rules that *1.0.0 ships the static compile-time check only* (fail-closed borrow/foreign-call rejection in `55.borrow/borrow_check/borrow_graph.spl:669-676` and `mod.spl:668-725`) and *call-scoped runtime pinning is deferred post-1.0.0*. Re-verified all 5 existing resource borrow specs (**22/22 PASS**). | None (held per explicit 2026-12-23 owner decision & `blk_vps2d_design`) | `blk_vps2d_design`: post-1.0.0 design and implementation of call-scoped runtime pinning with a foreign-call retention test. | **`STAYS BLOCKED`** (post-1.0.0 deferred per owner decision 2026-12-23) |
| Pre-existing MIR visibility regression: `text_map_without` (`mir_lowering_types.spl:1908`) | Confirmed live failure on `release/1.0.0`: `text_map_without` was private (`fn`) while siblings `mir_type_map_without` (`:1920`) and `i64_map_without` (`:1930`) were `pub fn`, yet `_MirLowering/returned_struct_free_v1.spl:34,:7208` and `_MirLowering/module_lowering.spl:345,:5477` import and call it without a baseline entry. Caused `literal_object_local_release_spec.spl` (1/16 PASS, 15 FAIL) and `object_lend_factory_release_spec.spl` (2/24 PASS, 22 FAIL) to abort with `semantic: private fn text_map_without ... is not visible`. | Marked `text_map_without` `pub fn` with `@allow(primitive_api)` in `src/compiler/50.mir/mir_lowering_types.spl`; bumped `compiler_mir` to `2.190.0` in `config/build/carbon_lib_packs.sdn` and resealed `.csm`. | None | **`FIXED & VERIFIED`** (**40/40 PASS** across both MIR specs) |

---

## Detailed Audit & Verification

### 1. `private_stdlib_imports_refused_outside_baseline_checkout_2026-12-23`

- **Canonical Shard:** `doc/08_tracking/bug/db/private_stdlib_imports_refused_outside_baseline_checkout_2026-12-23.sdn` (`P2`, `status: fixed`, closed in `8a33767d01`)
- **Code Audit:**
  1. `src/compiler_rust/compiler/src/interpreter_module/module_loader.rs:1261-1309`: `private_import_baseline_for` checks the enclosing `.git` repo root first (preserving the security invariant that a nested baseline inside a repo cannot whitelist pairs), and outside any `.git` checkout falls back to `private_import_package_root(&abs, importer)`, accepting baselined pairs only when canonicalized `importer` lies under `<package_root>/src` or `<package_root>/examples`.
  2. `src/compiler/20.hir/hir_lowering/_Items/module_import_resolution.spl:373-425`: self-hosted HIR mirror implements the identical `private_import_package_root` rule.
  3. Installer coverage: `.deb`/`.rpm`/FreeBSD `.txz`/`.spk` and Windows NSIS (`config/packaging/windows/simple.nsi` + `.github/workflows/release.yml`, landed in `99a3dfd9c3`) all ship `scripts/check/private_import_baseline.txt` alongside `src/lib/`.
  4. Wave 3A (`8a33767d01`, investigation log 7) verified the fresh `release/1.0.0` Rust seed against an unpacked `rc.86` package (no `.git`) importing `Engine2D` cleanly (`rc=0`), and closed the canonical shard as `fixed`.
- **Freshly Executed Existing `_spec.spl` Paths (`2` distinct, 8/8 PASS):**
  1. `test/01_unit/compiler/hir/private_import_installed_package_spec.spl` — **6/6 PASS** (`outcome=OK declared>=6 executed=6 passed=6 failed=0`)
  2. `test/01_unit/compiler/hir/private_import_installed_package_prevention_spec.spl` — **2/2 PASS** (`outcome=OK declared>=2 executed=2 passed=2 failed=0`)
- **Recommended Disposition:** **`CLOSE`** (already closed as `fixed` in canonical shard via `8a33767d01`; re-verified clean with zero regressions).

---

### 2. `resource_borrow_runtime_pinning_missing_2026-12-25`

- **Canonical Shard:** `doc/08_tracking/bug/db/resource_borrow_runtime_pinning_missing_2026-12-25.sdn` (`P2`, `status: open`)
- **Explicit Owner Decision & Blocker (`blk_vps2d_design`):**
  - Shard description line 0: *"The borrow checker refuses at compile time to move or release a resource that is borrowed. There is no pinning at run time: nothing keeps the resource in place while a foreign function still holds it. The owner decided on 2026-12-23 that 1.0.0 has the static check only and runtime pinning comes later."*
  - Sibling shard `doc/08_tracking/bug/db/resource_borrow_pinning_not_enforced_2026-08-07.sdn` log 7: *"Fable decision 2026-12-23 6: 1.0.0 has the static check only: a move or drop of a resource while a borrow is live across a foreign call is a compile error. Runtime pinning later, as its own design row."*
  - Blocker `blk_vps2d_design` (`code_residual`, `doc/05_design/language/resource/foreign_call_borrow_origin.md`): *"Design and implementation of call-scoped runtime pinning after 1.0.0, with a test in which a foreign call holds a resource"*.
- **Code Audit:**
  1. `src/compiler/55.borrow/borrow_check/borrow_graph.spl:669-676`: `BorrowGraph.record_move` consults `borrow_set.borrows_of(place)` and reports `record_consume_borrow_error` when moving or dropping a place with an active borrow.
  2. `src/compiler/55.borrow/borrow_check/mod.spl:668-725`: `record_direct_call_contract_v1` enforces checked short-call contracts for `MirCallOrigin.Foreign` and `MirCallOrigin.Unknown` even in legacy (non-`@no_gc(strict)`) bodies, and `record_short_call_contract` restricts published local summaries strictly to `MirCallOrigin.Source` callees so an extern cannot acquire a local function's non-retaining proof by name.
  3. `doc/05_design/language/resource/foreign_call_borrow_origin.md:40-42` explicitly scopes the 1.0.0 mechanism as compile-time fail-closed enforcement rather than runtime handle pinning.
  4. Adding ad-hoc runtime pinning on `release/1.0.0` would require a new runtime ABI/pin-table design and would directly contradict the 2026-12-23 owner ruling deferring runtime pinning to post-1.0.0.
- **Freshly Executed Existing `_spec.spl` Paths (`5` distinct, 22/22 PASS):**
  1. `test/01_unit/compiler/resource/resource_borrow_pinning_spec.spl` — **3/3 PASS** (`outcome=OK declared>=3 executed=3 passed=3 failed=0`)
  2. `test/01_unit/compiler/resource/resource_borrow_pinning_prevention_spec.spl` — **2/2 PASS** (`outcome=OK declared>=2 executed=2 passed=2 failed=0`)
  3. `test/01_unit/compiler/resource/foreign_call_borrow_origin_spec.spl` — **8/8 PASS** (`outcome=OK declared>=8 executed=8 passed=8 failed=0`)
  4. `test/01_unit/compiler/resource/resource_move_while_borrowed_spec.spl` — **3/3 PASS** (`outcome=OK declared>=3 executed=3 passed=3 failed=0`)
  5. `test/01_unit/compiler/resource/resource_pinning_lifetime_spec.spl` — **6/6 PASS** (`outcome=OK declared>=6 executed=6 passed=6 failed=0`)
- **Recommended Disposition:** **`STAYS BLOCKED`** (post-1.0.0 deferred per explicit 2026-12-23 owner/Fable decision 6; keep `blk_vps2d_design`).

---

### 3. Pre-Existing Visibility Regression: `text_map_without` (`src/compiler/50.mir/mir_lowering_types.spl:1908`)

- **Pre-Fix Reproduction (on `origin/release/1.0.0` @ `3b1dbaa7a3`):**
  - `test/01_unit/compiler/50.mir/literal_object_local_release_spec.spl`: `outcome=ERROR declared>=16 executed=16 passed=1 failed=15`
  - `test/01_unit/compiler/50.mir/object_lend_factory_release_spec.spl`: `outcome=ERROR declared>=24 executed=24 passed=2 failed=22`
  - Error: `semantic: private fn text_map_without of module .../src/compiler/50.mir/mir_lowering_types.spl is not visible to .../src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl; mark it pub or export it`
- **Root Cause:** `text_map_without` (`src/compiler/50.mir/mir_lowering_types.spl:1908`) remained private (`fn`) while its sibling local-id map helpers `mir_type_map_without` (`:1920`) and `i64_map_without` (`:1930`) were already marked `@allow(primitive_api)` + `pub fn`, even though `_MirLowering/returned_struct_free_v1.spl:34,:7208` and `_MirLowering/module_lowering.spl:345,:5477` import and call `text_map_without` across module boundaries without a `private_import_baseline.txt` entry.
- **Fix Applied:**
  - `src/compiler/50.mir/mir_lowering_types.spl`: added `@allow(primitive_api)` and `pub` to `text_map_without` (matching `mir_type_map_without` and `i64_map_without`).
  - `config/build/carbon_lib_packs.sdn`: bumped `compiler_mir` minor/ABI version `2.189.0` (`2`, `189`) -> `2.190.0` (`2`, `190`) and resealed via `scripts/check/reseal-sdn-crc32.shs` (removing superseded `.csm`).
- **Post-Fix Verification (`2` distinct `_spec.spl` files, 40/40 PASS):**
  1. `test/01_unit/compiler/50.mir/literal_object_local_release_spec.spl` — **16/16 PASS** (`outcome=OK declared>=16 executed=16 passed=16 failed=0`)
  2. `test/01_unit/compiler/50.mir/object_lend_factory_release_spec.spl` — **24/24 PASS** (`outcome=OK declared>=24 executed=24 passed=24 failed=0`)

---

## Aggregate Verification Summary

- **Total Existing Simple Unit Specs Executed (`9` distinct `_spec.spl` files via seed `--mode=interpreter --no-db`):** **70/70 PASS (0 failed, 0 skipped)**
  - Private stdlib installed-package specs (2 files): **8/8 PASS**
  - Resource borrow & foreign-call origin specs (5 files): **22/22 PASS**
  - MIR object-release specs fixed by `pub fn text_map_without` (2 files): **40/40 PASS** (up from 3/40 PASS, 37 FAIL)
