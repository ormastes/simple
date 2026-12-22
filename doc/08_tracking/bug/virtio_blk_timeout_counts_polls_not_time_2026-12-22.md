# VirtIO block requests time out by poll count, not by time

**Status:** open. Found 2026-12-22 by the ARM64 power-cut matrix (TODO 1580).

`BLK_COMPLETION_TIMEOUT_POLLS` in `src/os/drivers/virtio/_VirtioBlk/driver_class.spl`
is 1,000,000 poll iterations, "about 1 s at typical QEMU speeds". A slow host
flush exceeds it, and the driver reports `virtio-blk flush timeout; durability
indeterminate`. The mount or replacement then fails, although the device
completes the request later.

**Observed:** six matrix states (`replace-038` to `replace-043`) failed on a busy
disk and passed when rerun alone. The later run of 141 states had no failure.

**Fix:** measure the wait with the architecture timer and allow several seconds
for a flush. The ARM64 guest already reads `CNTVCT_EL0` in its
boot code. Until then, rerun failed matrix states alone before treating them as
recovery failures, and do not use the matrix as an automatic release gate.
