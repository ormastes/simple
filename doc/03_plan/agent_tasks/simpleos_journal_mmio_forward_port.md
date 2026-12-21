# SimpleOS release 1.0.0 forward port

The destination is [ormastes/simple-os](https://github.com/ormastes/simple-os).
The release compatibility changes and their regression cases travel together.
The standalone port is pending.

## FAT32 journal

Port the sector and payload read helpers from `src/os/kernel/fs/fat32_atomic_replace.spl`
to both recovery and commit. Preserve the per-copy reserved bits when reclaiming
a cluster. A device read error must stop bank selection before any write.
Keep checksum fallback for fully read invalid records. Carry the two FAR-003
cases from `fat32_atomic_replace_recovery_spec.spl` and check an interruption
between FAT copies with different reserved bits.

## ARM64 VirtIO networking

Port the MMIO branch of `VirtioNetDriver.recv_frame_poll` ahead of the legacy
PCI queue check. Carry the ARM64 guest probe in `virtio_net_probe_entry.spl`
to the standalone examples tree. Verify an empty receive followed by a real
ARP reply through the Simple driver. Keep the separate C driver test for an
empty queue followed by DHCP OFFER and ACK under QEMU user networking.
