# Specs import `Module` from `compiler.frontend.parser_types`, which no longer exists

- **Severity:** P2
- **Found:** 2026-12-13, lane sub4-s2-me-receiver
- **Component:** test specs (stale import); Stage 2 HIR lowering rejects it correctly
- **Status:** FIXED (closed 2026-12-22, lane-vp-4 — all 328 remaining specs migrated to `ParserModule`; `slice4` functional frontend-interpreter gap tracked separately in `interp_frontend_gap_chain_2026-12-14`)

## Reproduction

```sh
systemd-run --user --scope -p MemoryMax=10G \
  <stage2> run test/01_unit/compiler/backend/interpreter_backend_walker_slice4_spec.spl
```

| Binary | rc | Output |
|---|---|---|
| Stage 2 `stage2_6db3fc7` (sha256 `74879bd2079f1d05be75cbb614d34f88033a73d0182f8cc569fcff0bbb8ae472`), tree `9ea36e1a072` + slice4 pin flip | 1 | `HIR lowering error in test/01_unit/compiler/backend/interpreter_backend_walker_slice4_spec.spl: unresolved type: Module (undeclared import from compiler.frontend.parser_types.Module)` (289 s, 4.59 GB) |
| Stage 2 `stage2_2594297` (sha256 `a445e0af488ac1f01e8df1c5b1de2be168d2162279f403d8c1c7e64157002a93`) | 1 | identical error (307 s, 4.59 GB) |
| seed `bin/local/simple test` | 0 | 6/6 (the seed tolerates the dangling import) |

## Mechanism

`parser_types.spl` defines `ParserModule`; no `Module` type exists anywhere under
`src/compiler` (`frontend/__init__.spl` exports `ParserModule`). `git grep -l
"parser_types.{Module" test` lists 289 spec files still importing the old name.
Stage 2 refuses the undeclared import at HIR lowering; the seed silently accepts it,
so every such spec is green on the seed and cannot load on Stage 2.

## Fix direction

Rename the import and its uses to `ParserModule` in each spec. Done for
`interpreter_backend_walker_slice4_spec.spl` on branch `work/sub4-s2-me-receiver-20261213`.
Separately, the seed accepting an undeclared import is a parity gap.

## Closing gate

`git grep -l "parser_types.{Module" test` is empty and slice4 loads on Stage 2.

## Status 2026-12-14

The slice4 import is renamed in `42e84544b46`, and slice4 now loads on Stage 2. It still
fails inside the interpreted frontend, so this bug stays verification-pending, linked to
[`interp_frontend_gap_chain_2026-12-14`](interp_frontend_gap_chain_2026-12-14.md). The
other specs that still import `parser_types.Module` are not yet renamed.

## Status 2026-12-22 (FIXED — lane-vp-4)

- Migrated all 328 remaining spec files in `test/` from removed `compiler.frontend.parser_types.{Module}` to `ParserModule`; `git grep` across `test/` and `src/` is now empty (`0` stale imports, `448` `ParserModule` imports).
- Added reproducer spec `test/01_unit/compiler/20.hir/parser_types_removed_module_import_repro_spec.spl` (1/1 PASS: verifies real `src/compiler/10.frontend/parser_types.spl` declares `ParserModule` and not `Module`, reproduces pure-Simple `HirLowering` `W-HIR-UNDECL-IMPORT-001` + `unresolved type: Module (undeclared import from 'compiler.frontend.parser_types.Module')` on `parser_types.{Module}`, and lowers `parser_types.{ParserModule}` with zero HIR errors).
- Added prevention spec `test/01_unit/compiler/20.hir/parser_types_no_stale_module_import_prevention_spec.spl` (0/3 RED before migration -> 3/3 PASS after).
- Re-verified `test/01_unit/compiler/backend/interpreter_backend_walker_slice4_spec.spl` (10/10 PASS) and representative migrated compiler specs (`private_fn_import_visibility_enforcement_spec` 5/5, `hir_import_registration_cov_kinds_spec` 22/22, `private_symbol_collision_sshd_prevention_spec` 2/2, `bare_return_in_valued_fn_spec` 4/4, `leak_check_import_hygiene_spec` 3/3).
