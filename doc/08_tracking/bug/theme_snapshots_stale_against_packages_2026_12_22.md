# Generated theme snapshots were stale against their packages

- **Status:** fix-implemented-verification-pending (P2) — regenerated on `work/rel100-theme-css-20261222`, and again for the final four-theme design at `519515012af7a`; no gate keeps them in step. The row in `bug_db.sdn` said P3 open until 2026-12-24; it now says the same as this line.
- **Found:** 2026-12-22, theme-css lane, before any theme edit (commit `9d5a46d3200a2`)

## Evidence

The theme compiler functions of `src/app/cli/theme_sync.spl` (`cmd_compile_snapshot_to_spl`) were built natively on
rc.71 and run in a clean export of `config/themes` at `9d5a46d3200a2`. The manifest hash each package produces was
compared with the hash recorded in the committed `src/lib/common/ui/generated/<id>_theme_snapshot.spl`.

| Snapshot | Package manifest (first 12 hex) | Committed file | Manifest | Material hash |
|---|---|---|---|---|
| aetheric_dark | c4ebb7d5166d | 52ea7b9730c6 | differs | same |
| fluid_light | ea1239fdabaa | f0cc98550327 | differs | same |
| fluid_dark | c8853fba2fc0 | 9201361eb6c3 | differs | same |
| aqua_light | a1fb7e8395d5 | 309ea7576d81 | differs | same |
| liquid_light | fdadd660e511 | ecdcd94a03d9 | differs | same |
| aqua_dark | 806a1f7d2535 | 806a1f7d2535 | same | same |
| liquid_dark | e72cd0aeafc1 | e72cd0aeafc1 | same | same |

Five of seven differed. For aetheric_dark, fluid_light and fluid_dark the regenerated file also differs in about 110
lines of composed CSS, so SimpleOS and the diskless paths, which install these snapshots, painted an older theme than the
hosted path, which loads the package. The material numbers were unaffected.

## Why nothing caught it

- The parity assertions live in `test/01_unit/lib/common/ui/theme_package_spec.spl`,
  `css_liquid_theme_e2e_spec.spl` and `theme_render_snapshot_spec.spl`. They run only on the interpreter, where on
  rc.71 the theme loader fails (`text + char` in `_split_top_level_commas`, `theme_package.spl`).
- The generator module `app.cli.theme_sync` does not build natively: its import `std.play.wm.mod` fails MIR lowering
  (`unresolved method call: is_none`, `src/lib/nogc_sync_mut/play/wm/mod.spl:264`). Interpreted, a run of the nine
  snapshots grew to 68 GB and was stopped.

## State

All nine snapshots were regenerated on the branch and checked against the source files without Simple
(`tools/theme-four-config/verify_snapshots.js`: composed CSS equals shape + family widgets + base + theme widgets + icons;
material numbers equal the token values).

## To close

1. A check that fails when a committed snapshot's manifest hash differs from its package, runnable without the
   interpreter (the script above is one form).
2. `theme-sync compile-to-spl --snapshot` usable on the released toolchain: split the snapshot compiler out of
   `theme_sync.spl` so it does not import `std.play.wm.mod`, or fix that module's native build.
