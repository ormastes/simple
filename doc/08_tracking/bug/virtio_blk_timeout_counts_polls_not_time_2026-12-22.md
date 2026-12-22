# VirtIO block requests timed out after less than half a second

**Status:** fixed 2026-12-22. Found by the ARM64 power-cut matrix (TODO 1580).

`BLK_COMPLETION_TIMEOUT_POLLS` in `src/os/drivers/virtio/_VirtioBlk/driver_class.spl`
was 1,000,000 polls, "about 1 s at typical QEMU speeds". A slower host flush made
the driver report `virtio-blk flush timeout; durability indeterminate`. The mount
or replacement then failed, although the device completed the request later.

**Observed:** with the disk images on a busy disk, 15 and then 16 of 141 matrix
states did not mount. All 15 failures of the first run passed when rerun alone.

**Reproduced** with a host flush of fixed length (ARM64 QEMU TCG, one state). The
driver accepted a first flush of 400 ms and failed at 500 ms per flush.

**Fix:** 100,000,000 polls. The same state now accepts a first flush of 40 s and
fails at 70 s. The full matrix passes 141 of 141 with the images on disk.

**Limit:** the wait still counts polls, so it is shorter on a faster CPU and a dead
device takes up to a minute to report under TCG. Use the architecture timer if a
target needs an exact limit. No regression test covers it, because the test needs
a QEMU with a slowed flush.
