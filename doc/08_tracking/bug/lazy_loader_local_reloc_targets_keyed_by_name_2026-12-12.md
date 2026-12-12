# Lazy ModuleLoader keys Local relocation targets by name

**Filed:** 2026-12-12 (found while fixing the compat loader, #16067 review item 1)
**Status:** closed (2026-12-12, independently verified; see "Resolution")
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

- a Local target in a non-Code section (e.g. a separate data section): refused
  explicitly ("... is in non-Code section N"), checked via `smf_section_kind`;
- a size-0 Local (e.g. a label) or a Local of any other type (`Type`, which is
  what writer `Section` symbols decode to, `Trait`, `Constant`, ...):
  "Unresolved symbol at index N";
- a referenced Local sharing a Global/Weak symbol's name: refused, because the
  reader's exported set (`_SmfReaderMemory/header_parser.spl`
  `exported_symbols`) is name-keyed and silently drops one of the two.

## Resolution (2026-12-12)

- `moduleloader_load` keys Local relocation targets by symbol-table index
  (`{path}#local:{index}:{name}`, separate `local_addrs` table) and fails
  closed on an unmapped Local target or a non-Local target sharing a Local's
  name (landed by lane `claude-rel100-laneb-20261212`).
- Residual closed here: `moduleloader_apply_relocations` has no product caller, only one test caller (the
  v1.3 acceptance case in `hot_swap_identity_accept_spec.spl`), so it was
  fixed rather than deleted. It is fail-closed, not index-keyed: it still
  resolves through name-keyed tables, so before any page is made writable it
  refuses (a) any table in which a Local's name is not unique and (b) a
  relocation whose Local target the loaded module never mapped (that target
  resolved to 0 and then fell back to another module's same-named global in
  `global_symbol_addresses`). Its GOT key is unchanged (`{path}#local:{name}`,
  the exec-mapper key `smf_group_batch_load.spl` maps Locals under). Follow-ups (Fable review 2026-12-12): older error paths (failed
  `apply_smf_relocations` / GOT attach, out-of-range `symbol_index`) still
  return with the page RW and partial patches; the function must be
  index-keyed (or deleted with its test case moved to a live path) before any
  product caller is wired in.
- Independent verification on `origin/release/1.0.0` `20f157458ec` with
  `bin/local/simple` (Rust seed v1.0.0-rc.1, 55214880 bytes, mtime
  2026-12-07 14:41, sha256 prefix `c51f041049ac5486`), `MemoryMax=8G`:
  `lazy_loader_local_reloc_target_index_spec` 5/5 on base; with the 4 new
  `moduleloader_apply_relocations` cases, 6/9 on the base loader (the
  unmapped-Local case returned Ok, i.e. bound the foreign global), 9/9 with
  the fix; `compat_loader_local_reloc_target_spec`
  13/13; `hot_swap_identity_accept_spec` 5/5.
