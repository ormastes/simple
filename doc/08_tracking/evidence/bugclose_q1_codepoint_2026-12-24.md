# Code point text in all six SimpleOS boot runtimes, lane Q1, 2026-12-24

Guests ran in QEMU (TCG) on linux_aarch64. No board. riscv64: OpenSBI. arm64: AAVMF pflash, limine.
x86_64: OVMF pflash, limine. riscv32, arm32 and x86_32 have no firmware lane and boot with `-kernel`,
which is not firmware evidence.
S2C is the admitted Stage 2 of 52511d7e419 (sha256 e5941fe64de1041f7e8070d40f3bbbfde77055a9f533905aca379902f0840e6b).
Source: bc8db009e4d4952045838448046d2ab192d73edf.

| Check | Fixed | Fix (ce8d7997bc3) undone |
|---|---|---|
| `boot_codepoint_probe_spec.spl`, S2C | 2/2 | see below |
| `boot_text_probe_spec.spl`, S2C | 4/4 | arm64 and x86_32 do not link; x86_64 (built by the seed) prints four wrong characters (bugclose_q1_2026-12-23.md) |
| `text_codepoint_contract_spec.spl`, seed | 1/1 | not run; it tests the shared function on the host, not its use in the boot files |
| `codepoint`, riscv64 OpenSBI | right (dff49b966f4692cd) | does not link |
| `codepoint`, riscv32 `-kernel` | right (0527efa0bdae526d) | does not link |
| `codepoint`, arm32 `-kernel` | right (2e5ef59ea297b8f7) | not run |

In brackets: start of the sha256 of the serial transcript; the arm32 one changes with each boot, because the
boot prints a random canary. The undone kernels were built by S2C from
d4989f442ae with the change to the riscv64 and riscv32 boot files taken back.

The x86_64 copy of the shared function is in rt_extras.c, which only the Rust seed links. Its run through
OVMF, right with the fix and four wrong characters without it, is in bugclose_q1_2026-12-23.md. The x86_64
receipt here covers the code points that `text` prints through rt_char_from_code.

riscv32 and arm32 have their own probe file. The frozen boot files of this repository have no
`rt_interp_cstr`, so code from the self-hosted compiler cannot print a text there; the probe sends the
bytes to the serial port itself.

Run a boot spec with
`PROBE_EXPORT_ENTRY=1 BOOT_PROBE_SIMPLE_BIN=<compiler> SIMPLE_LIB=src <seed> test <spec> --mode=interpreter`.
