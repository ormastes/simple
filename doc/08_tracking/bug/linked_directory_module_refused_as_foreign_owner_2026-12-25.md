# A module imported through a linked directory is refused

**Status:** open (the first refusal is repaired, three later ones are not)
**Severity:** P1, a valid program does not compile
**Found:** 2026-12-25, combined Stage 2 of source 7183100e1a6

```
simple compile test/fixtures/repro/vpclean_ci/directory_alias_import.spl --format=smf
HIR lowering error in src/app/t32_cli/access_error.spl: source declaration facts do not belong to this HIR module owner
```

`src/app/t32_cli` is a Git link to `examples/10_tooling/trace32_tools/t32_cli`. The loader names the module after the
real directory; the driver lowers it under the path of the link. `parsed_module_matches_owner_v1` compared the two
names. It now also accepts the owner when the surface registered under the parsed name is the same file.

`simple run` is refused in the same way. `native-build` is not: its source snapshot holds the linked directory as a
real directory, so path and name agree.

Another file with the same last name, and a link that points nowhere, are still refused (spec
`test/01_unit/compiler/driver/frontend_overlay_module_name_binding_spec.spl`).

## Still refused behind the owner check

Found in the review of the repair with the same Stage 2 and a link that passes the old check by its suffix rule
(`src/app/zzlnk -> ../zzlnk`), `compile --format=smf`. The same programs without the link pass.

| Imported through the link | Result |
|---|---|
| function, struct, enum, both spellings in one program | compiles |
| method of a struct | `E-BACKEND-LLVM-CALL-ORIGIN zzlnkf.m.ZzRec.sum` |
| class | `missing class provider metadata for zzlnk.m.ZzBox` |
| module `val` or `var` | `missing provider declaration for imported global 'app.zzlnk.m::zz_count'` |

By reading: symbols carry the name of the link (`module_filename`), the provider tables the real name (`module.name`).
`t32_cli/mod.spl` imports module variables through `app.mcp_t32`, so the real T32 CLI is expected to fail still (not run).

Possible repair, not tried: `driver_module_owner_filename_v1` answers the module name for such a module, as it does for
a composition overlay.

To do: that repair with a spec per line of the table, then compile and run the program above with a self-hosted
compiler that has both repairs.
