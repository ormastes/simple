# Lazy ModuleLoader keys Local relocation targets by name

**Filed:** 2026-12-12 (found while fixing the compat loader, #16067 review item 1)
**Status:** open
**Area:** compiler / loader (`src/compiler/99.loader/loader/module_loader.spl`)

The lazy loader binds each Local code symbol under the segment-mapper key
`"{path}#local:{name}"` and stores it in `symbols[smf_sym.name]`; relocations are
then resolved by name (`resolved` is built from `ordered_symbols` by name). Two
Local symbols that share a name therefore either fail the load ("Symbol ... is
already bound" for a different offset) or resolve to the same address. It also
refuses a Local that shares an export's name ("Native SMF local symbol name is
empty or duplicated").

The compat loader had the same defect and now keys Locals by symbol-table index
(`module_loader_compat.spl`, `_compat_reloc_target_key`; spec
`test/01_unit/compiler/loader/compat_loader_local_reloc_target_spec.spl`, cases
"... keyed by symbol index"). The lazy loader needs the same treatment; port
those two duplicate-name cases to a lazy-loader spec first.

## Compat loader: Local targets that still fail closed (not fixed)

After the 2026-12-12 fix the compat loader maps referenced Local `Function` and
`Data` symbols with `size > 0` in the module's single mapped Code section.
Still refused (load error, never a wrong binding):

- a Local target in another section (e.g. a separate data section): pulls a
  second section in and trips "Relocation target section is ambiguous across
  multiple Code sections";
- a size-0 Local (e.g. a label) or a Local of any other type (`Type`, which is
  what writer `Section` symbols decode to, `Trait`, `Constant`, ...):
  "Unresolved symbol at index N";
- a referenced Local sharing a Global/Weak symbol's name: refused, because the
  reader's exported set (`_SmfReaderMemory/header_parser.spl`
  `exported_symbols`) is name-keyed and silently drops one of the two.
