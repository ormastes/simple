# Evidence: Retire Zero-Caller `HirForwardDecl` Pass and Close T15 (`2026-12-21`)

- **Lane:** `rel100-close-t15-hir-forward-decl` (branch `work/rel100-close-t15-hir-forward-decl-20261221`)
- **Base SHA:** `970f788a7353948ed23bb302c3e77ad4205f57c2` (`origin/release/1.0.0`)
- **Bug:** `t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07` (`P3`, `closed`, `bug_disposition=fixed`, `bug_closure=fixed/closed`)
- **Linked TODO:** `#1242` (`closed`, `todo_disposition=obsolete`)
- **Environment:** `linux-aarch64` (`Linux aarch64`)
- **Runtime:** `/home/yoon/dev/simple/bin/local/simple` (Rust bootstrap seed, NOT stage4/pure_simple)
- **Runtime SHA-256:** `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
- **Execution mode:** `interpreter` (`--mode=interpreter`, wrapped in `systemd-run --user --scope -p MemoryMax=4G timeout 180`)

## 1. Zero-Caller & Safety Audit

Pre-removal `git grep -nE 'hir_forward_decl|HirForwardDecl|hir_forward_lowering|t15_hir_forward_decl'` confirmed:

- **Zero production callers** of `hir_forward_decl.spl` or `hir_forward_lowering.spl` anywhere under `src/`.
- **Zero references** in `src/os/`, `src/compiler_rust/`, `config/`, `scripts/bootstrap/`, `.github/`, `Makefile`, `build.rs`, or `Cargo.toml`.
- `hir_forward_lowering.spl` imported `compiler.hir.hir_forward_decl.{HirForwardDecl}` and had zero production callers (only its own staged specs and one file-text check in `text_index_char_switch_readiness_spec.spl:178`).
- `src/compiler/source_inventory.lock` listed both `20.hir/hir_forward_decl.spl` and `20.hir/hir_forward_lowering.spl` (drift-gate lockfile, not a frozen/bootstrap manifest).

Post-removal `git grep -nE 'hir_forward_decl|HirForwardDecl|hir_forward_lowering' -- src/ test/ scripts/ config/`:

- **Zero `use`/import lines** across `src/` and `test/`.
- Only 6 comment lines and 1 prose diagnostic string remain (left untouched as non-code historical notes):
  - `src/compiler/35.semantics/join_point_model.spl` (lines 17, 35, 84, 124, 125)
  - `src/compiler/35.semantics/zero_forward_path_gate.spl` (line 26)
  - `src/compiler/90.tools/verify/forward_hop_scan.spl` (line 24)

## 2. Files Changed

### Deleted (7)
- `src/compiler/20.hir/hir_forward_decl.spl`
- `src/compiler/20.hir/hir_forward_lowering.spl`
- `test/01_unit/compiler/hir/hir_forward_decl_spec.spl`
- `test/01_unit/compiler/hir/hir_forward_lowering_spec.spl`
- `test/03_system/compiler/hir/hir_forward_decl_acceptance_spec.spl`
- `doc/06_spec/03_system/compiler/hir/hir_forward_decl_acceptance_spec.md`
- `doc/06_spec/01_unit/compiler/hir/hir_forward_lowering_spec.md`

### Updated
- `src/compiler/source_inventory.lock` — removed `20.hir/hir_forward_decl.spl` and `20.hir/hir_forward_lowering.spl`.
- `test/01_unit/compiler/held_verify/text_index_char_switch_readiness_spec.spl` — removed the `hir_forward_lowering.spl` read/assertion; kept the `hir_definitions.spl` check intact.
- `doc/08_tracking/bug/t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07.md` — `Status: CLOSED (P3)` + closure summary.
- `doc/08_tracking/bug/db/t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07.sdn` (+ `.csm`) — `status=closed`, `updated_at=2026-12-21`, v2 §9/§10 side tables (`bug_classification` `common`/`compiler.hir`/`maintenance`/`reviewed`, `bug_scope_selectors`, `bug_acceptance`, `bug_acceptance_receipts`, `bug_disposition=fixed`, `bug_closure=fixed/closed`, `bug_effort=not_applicable`), zero open `bug_blockers`, zero active `fail` receipts, and `close_evidence`.
- `doc/08_tracking/todo/todo_db.sdn` (+ `.csm`) — closed TODO `#1242` with `todo_disposition=obsolete` and `todo_effort=not_applicable`.

### Added (CU-015 close evidence)
- `test/01_unit/compiler/hir/hir_forward_decl_removed_repro_spec.spl`
- `test/01_unit/compiler/hir/hir_forward_decl_removed_prevention_spec.spl`

## 3. Executed Checks & Receipts

All spec runs used `SIMPLE_LIB=/tmp/bug-fix-lane-3/src systemd-run --user --scope -p MemoryMax=4G timeout 180 /home/yoon/dev/simple/bin/local/simple test <spec> --mode=interpreter`.

| Check / Spec | Result | Executed | Exit |
|---|---|---:|---:|
| `test/01_unit/compiler/hir/hir_forward_decl_removed_repro_spec.spl` | PASS | 2 | 0 |
| `test/01_unit/compiler/hir/hir_forward_decl_removed_prevention_spec.spl` | PASS | 4 | 0 |
| `test/01_unit/compiler/held_verify/text_index_char_switch_readiness_spec.spl` | PASS | 6 | 0 |
| `test/01_unit/compiler/hir/hir_types_spec.spl` | PASS | 96 | 0 |
| `test/01_unit/compiler/hir/hir_lowering_begin_module_spec.spl` | PASS | 3 | 0 |
| `sh scripts/check/check-dangling-references.shs` | `PASS -- 21700 file(s) checked, 0 dangling references` | 21700 files | 0 |
| `find doc/06_spec -name '*_spec.spl' \| wc -l` | `0` | — | 0 |

## 4. Note on Disposition & Policy

- `t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07` is closed with `status=closed`, `bug_disposition=fixed`, `bug_closure=fixed/closed` because retiring the zero-caller dead pass directly resolves the dead-code defect, carries two distinct existing CU-015 `_spec.spl` files (`close_evidence`), and satisfies `tracking_policy_v2` `allowed_common_global` with real passing receipts on `linux-aarch64` (`rust_seed` / `seed` / `interpreter`).
- Linked TODO `#1242` ("Wire HirForwardDecl lowering pass into production compiler pipeline...") is closed with `todo_disposition=obsolete` since the target module it tracked is retired.
- Release qualification suites on other platforms remain independent per `tracking_acceptance_policy.md` §9.
