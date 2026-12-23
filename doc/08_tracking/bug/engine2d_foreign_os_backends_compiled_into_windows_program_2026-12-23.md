# GPU back ends of other systems are compiled into a Windows program

**Bug ID:** `engine2d_foreign_os_backends_compiled_into_windows_program_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/engine2d/engine.spl`
**Reproducible by:** native build of src/os/hosted/hosted_entry.spl for x86_64-pc-windows-gnu; look for engine2d Metal modules in its module list
**Shard:** `doc/08_tracking/bug/db/engine2d_foreign_os_backends_compiled_into_windows_program_2026-12-23.sdn`

## Description

`engine.spl` imports all GPU back ends without a choice by target system. The hosted window manager for Windows
therefore compiles the Metal back end too. By import analysis Metal and what only it needs are 22 modules with 495 KB of
source. That is roughly 0.6 GB of compiler memory, estimated from a complete build with 1.2 GB per MB of source.

Not measured: a build without these modules.

## Expected

A program contains only the back ends that can run on its target system. No back end that can run there is lost.

## Next

1. Find out which back ends cannot run on Windows. DirectX can. Metal cannot. The others are not checked yet.
2. A failing check first: the module list of a Windows program contains no back end of another system.
3. Select the imports by target system.
