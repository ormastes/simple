# The object step takes /usr/bin/clang-23, whatever the PATH says

**Date:** 2026-12-31. **State:** open. **Seen with:** rc.87 (aarch64 Linux host);
release/1.0.0 at 3d3874470393b has the same order in its source (read, not run).

## What happens

`native-build --backend llvm --target riscv64gc-unknown-none-elf` stops in every
unit on a host whose `/usr/bin/clang-23` has no RISC-V target:

    error: unable to create target: 'No available targets are compatible with
    triple "riscv64-unknown-none-elf"'

`/usr/lib/llvm-18/bin` first in the PATH changes nothing, and neither does a
folder first in the PATH that holds its own `clang-23`. `strace` shows
`execve("/usr/bin/clang-23", ...)` both times. The host has a clang 18 with
RISC-V, and that one compiles the LLVM text of all 209 units of the failed
build (209 of 209). The error came after 40 minutes, when all modules had
already passed HIR and MIR.

## The place

`src/compiler/95.interp/interpreter/llvm/tools.spl`:

- `clang_probe_candidates` puts `clang-23` first and plain `clang` last;
- `_find_tool_discover_outcome` (rc.87; on the tip
  `_find_tool_discover_outcome_for_target`) asks for each name first the folders
  of `SIMPLE_LLVM_BIN` and its relatives, then `/usr/bin/<name>`, and only then
  the PATH.

So `/usr/bin` always wins against the PATH.

## The tip

Partly better. Commit d478e12faeaf6 added `find_clang_for_target`, which passes
over a clang without the wanted target, but only the bare metal link
(`70.backend/backend/baremetal_native_link.spl`) calls it. The object step,
`_llvm_resolve_object_tools_v1` and `_llvm_preferred_object_tools_v1` in
`70.backend/backend/llvm_backend_tools.spl`, still calls `find_clang()` without
a target.

## Way around

`SIMPLE_LLVM_BIN=/usr/lib/llvm-18/bin`: that folder is asked first. With it rc.87
makes the RISC-V object of a small program on the same host.

## Repair (not done)

1. The object step passes its target triple to `find_clang_for_target`.
2. The PATH is asked before `/usr/bin`.
3. A missing target is reported before the first module, not after the last.
