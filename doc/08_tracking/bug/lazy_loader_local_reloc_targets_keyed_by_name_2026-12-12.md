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
