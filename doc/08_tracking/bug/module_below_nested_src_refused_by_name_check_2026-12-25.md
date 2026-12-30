# A module below a nested `src` folder is refused

**Status:** open
**Severity:** P2, a valid program does not compile; the refusal is loud
**Found:** 2026-12-25, in the review of 76db589b52a, no link involved

A program that imports a module from `examples/zzreal/src/tool/m.spl` stops in phase 2:

```
module surface name disagrees with its path derivation: ... module_name=examples.zzreal.src.tool.m derived=tool.m
```

By reading: the loader names the module by its path from the repository root (`_driver_physical_module_identity`).
The check in `src/compiler/20.hir/hir_lowering/module_surface_registry.spl` derives the name from what follows the
first `/src/` of the resolved path. The two cannot agree for such a file.

To do: a spec with this program, then one derivation for both.
