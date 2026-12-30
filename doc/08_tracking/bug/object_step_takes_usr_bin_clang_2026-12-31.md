# The object step takes /usr/bin/clang-23, whatever the PATH says

**Date:** 2026-12-31. **State:** rc.87 has it, repaired on release/1.0.0, two points
open (see the end). **Seen with:** rc.87 (aarch64 Linux host).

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

Repaired there. Since commit d478e12faeaf6 (2026-12-29) the object step asks for
a clang that knows the wanted target (`find_clang_for_target`), in the serial
lane and in the pool of `70.backend/backend/llvm_backend_tools.spl`. A Stage 2 of
2026-12-30 (sha256 d431057fd662...), with only `/usr/bin:/bin` in the PATH, asks
clang-23 for its targets, passes over it and makes the RISC-V object with
`/usr/bin/clang-18`. rc.87 is from 2026-12-25 and does not have this.

`/usr/bin` still comes before the PATH on the tip.

## Way around for rc.87

`SIMPLE_LLVM_BIN=/usr/lib/llvm-18/bin`: that folder is asked first. With it rc.87
makes the RISC-V object of a small program on the same host.

## Still open

1. When no clang has the target, say so before the first module, not after the
   last one. How the tip behaves then was not tried.
2. The PATH before `/usr/bin` would change what every host picks. That needs a
   decision and is not planned here.
