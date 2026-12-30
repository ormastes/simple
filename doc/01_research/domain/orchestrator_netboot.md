# Domain Research — `orchestrator_netboot`

## Standards & Protocols
- **DHCPv4 (RFC 2131 / RFC 2132):** Magic cookie `0x63825363`, Options 1, 3, 51, 53, 54, 60, 66, 67, 77 (User Class for iPXE loop prevention), 93 (Client System Architecture `u16` big-endian), 97 (Client UUID).
- **PXE / IANA Option 93:** `0x0000` (x86 BIOS), `0x0007` (x86-64 UEFI), `0x000b` (ARM64 UEFI), `0x0010` (x86-64 UEFI HTTP), `0x0013` (ARM64 UEFI HTTP), `0x001b` (RISC-V 64 UEFI).
- **TFTP (RFC 1350 + RFC 2347/2348/2349):** Opcodes `RRQ(1)`, `WRQ(2)` (explicitly refused with Error 2), `DATA(3)`, `ACK(4)`, `ERROR(5)`, `OACK(6)`. Negotiated `blksize` (8..65464), `tsize`, `timeout` (1..255).
- **HTTP Range Verification (RFC 9110 §14, Plan 3 §13.3):** Bounded chunk reader strictly requires HTTP `206` with exact `Content-Range`, matching strong `ETag`, exact length, and SHA-256 verification. Full-object `200`, `412`, and `416` responses fail closed.
- **Unattended OS Installers (Plan 3 §15):** Ubuntu Subiquity NoCloud (`user-data`/`meta-data`) with stable disk serial matching; FreeBSD `bsdinstall` config with `zfs`/`ufs` and single-quoted shell values.
- **Wake-on-LAN:** 102-byte UDP magic packet (`6 x 0xFF` + `16 x MAC`).
- **Single-Writer Volume Fencing (Plan 3 §14.2):** Monotonic `fencing_epoch`; second writer MUST be rejected until active writer is explicitly fenced.
