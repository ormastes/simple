# Vulkan does not always start in vulkan_exec_spec

**Status:** OPEN (P2). Found 2026-12-23 while the skip table was made and in review69 (F4).

`test/02_integration/app/tools/notebook/vulkan_exec_spec.spl` fails in some runs on the same host with the same files:

```
expected a usable device, got fail skip: vulkan-instance-init-failed
```

| runs | red | who |
|---|---|---|
| 8 | 1 | author of the skip table |
| 3 | 2 | reviewer, one of the two on the tree before the release merge, all with a 4 GB limit |
| 3 | 0 | coordinator, on the merged tree (#19992) |

These are observations and not a rate: the load of the host and the memory limits were not the same. Host: Linux aarch64, NVIDIA GB10;
Rust seed 21c05364c248. Several other lanes used the machine at the time.

The spec has no in-development tag, so a run of the whole suite on this host is red at random. The case fails by the decided table: the
host has a device and the lane cannot use it.

## Not the same as

- `vulkan_instance_init_fails_under_run_but_not_test_2026-08-25` (fixed): there `run` always failed.
- `vulkan_runtime_init_nvidia_create_device_contention_2026-11-13` is about creating the device, which comes after the
  instance. Same cause possible, not checked.

## To do

`rt_vulkan_init` records the reason of the failure; print `vulkan_sffi_last_error()` in the skip text. Then repeat the spec alone and beside another
Vulkan process, and with 4 GB and without a limit, to find out which of them makes it red.
