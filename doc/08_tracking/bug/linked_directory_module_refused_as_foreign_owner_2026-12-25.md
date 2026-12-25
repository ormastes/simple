# A module imported through a linked directory is refused

**Status:** verification_pending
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

To do: compile and run the program with a self-hosted compiler that has the repair.
