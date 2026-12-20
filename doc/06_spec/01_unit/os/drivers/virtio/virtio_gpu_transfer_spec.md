# VirtIO GPU transfer completion

REQ-018 is exercised by `test/01_unit/os/drivers/virtio/virtio_gpu_transfer_spec.spl`.

1. Allow a display flush after a successful 2D transfer (`0x1100`) and CPU synchronization.
2. Reject a missing resource (`0x1203`), a display-info reply (`0x1101`), and a timeout (zero).
3. Reject a successful transfer when CPU synchronization fails.

Run `python3 scripts/check/simpleos_virtio_gpu_transfer.py` on Linux with `qemu-system-aarch64` on PATH. Set `QEMU_SYSTEM_AARCH64` to override the executable.

A QEMU 8.2.2 control queue probe used a 32 × 32 resource. Before resource
creation the transfer returned `0x1203`. After creation and attachment of
4096 bytes of backing memory, transfer and flush each returned `0x1100`.
This checks the emulated 2D device protocol. Hardware acceleration requires
separate renderer evidence.
