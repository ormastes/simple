# A module imported through a linked directory is refused

**Status:** CLOSED (2026-12-27, verified on admitted Stage-2 `058249da04f4` across SMF, run, and LLVM native-build)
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

## The refusals behind the owner check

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

Repaired: `driver_module_owner_filename_v1` answers the module name, as it does for a composition overlay, when the
path spells another name and the resolved directory gives exactly the module's name.
`test/01_unit/compiler/driver/linked_directory_module_spec.spl` compiles to SMF and runs one program per line, and one
that uses both names of the module. With an empty cache 5 of 6 cases fail before and none after; a module `val` alone in
its file compiled before too. Interpreting all of them already worked with the owner check alone.

To do: compile and run the program above and the T32 CLI (`src/app/t32_cli/main.spl`) with a self-hosted compiler that
has both repairs. So far measured only with the driver from source under the seed.
