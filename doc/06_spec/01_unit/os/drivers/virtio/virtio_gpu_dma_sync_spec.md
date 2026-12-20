# VirtIO GPU DMA synchronization

The scenarios in `test/01_unit/os/drivers/virtio/virtio_gpu_dma_sync_spec.spl`
check allocation identity, wrapper behavior, and managed DMA ownership.

1. Confirm that the descriptor retains the allocation ID and device owner.
2. Check the wrapper's no-op synchronization and the kernel lane's allocation and synchronization calls.
3. Inspect command and response synchronization around notification, completion, and timeout.
4. Inspect both full and rectangular transfers. Each path must synchronize
   the framebuffer for the device before submission and for the CPU before
   evaluating the transfer result. A rejected result must return before
   writing the resource flush header.
5. Confirm that the driver records the uncached mapping assumption for ring allocations.
