# Boot linker places the GOT after `.heap` when the script nests `*(.got*)` in `.data`

- **Status:** open
- **Date:** 2026-12-22
- **Area:** `src/compiler/70.backend/linker/elf/elf_boot_link.spl` (`_bl_layout`)

## Symptom

`virtio_net_probe_entry.spl` for ARM64 SimpleOS, linked by the default internal
linker, is an 881,260,712-byte file. The LLD link of the same guest is 207,728
bytes. The internal output has `.got` (PROGBITS) after `.bss`, `.stack` and
`.heap`, so the file carries the NOBITS range as zeros.

The address matters as well as the size. `.got` lies beyond `_kernel_load_end`,
and `crt0.S` copies only `[_start, _kernel_load_end)` when a boot loader places
the image away from its link address. The GOT would not move with the image.
QEMU `-kernel` loads at the link address, so that boot passes.

## Cause

`arm64/linker.ld` placed `*(.got*)` inside `.data`. `_bl_layout` recognizes only
an output section named `.got`. Any other script gets the orphan position after
every command. LLD matches its synthetic `.got` against the nested pattern.

## Workaround

`arm64/linker.ld` and `arm64/fs_exec_linker.ld` now declare a `.got` output
section before `.bss`. The ARP guest links to 190,712 bytes with the internal
linker, `.got` lies below `_kernel_load_end`, and the QEMU ARP check passes.
LLD places the section the same way.

Two limits remain. The internal linker refuses a link when an object has its own
live `.got*` input section and a GOT relocation, which no current guest object
does. `src/os/kernel/arch/arm64/linker.ld`, the internal linker's ARM64 fallback
script, still has no `.got` section.

## Remaining fix

Place the synthetic GOT at the first `*(.got*)` pattern inside any output
section. Until then, reject a script whose GOT would follow a NOBITS section.

## Related: `--linker-script` ignored for ARM64 SimpleOS

`native-build --target aarch64-unknown-none --linker-script <other.ld>` produced
an ELF byte-identical to the default script's, with exit status 0 and no
warning. `link_simpleos_arm64` reads only `SIMPLE_NATIVE_BUILD_LINKER_SCRIPT`,
which no Simple source sets. Set that variable to select a script until the
option is forwarded.

Changing that variable between two builds with the same `--cache-dir` is not
enough: the second build reported `link=reused` and returned the old ELF. Use a
fresh cache directory after changing the script selection.
