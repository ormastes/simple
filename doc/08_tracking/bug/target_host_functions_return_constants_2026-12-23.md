# `TargetArch.host()` and `TargetOS.host()` return constants

**Status:** FIXED (P3)
**Date:** 2026-12-23 (closed 2026-12-27)

`src/lib/common/target.spl` previously returned hardcoded `TargetArch.X86_64` and `TargetOS.Linux` regardless of the host.

## Resolution

- Commit `a3dce549ab` removed the constant `TargetArch.host()` and `TargetOS.host()` functions from the pure tier (`std.common.target`), added explicit host-name mappers (`target_arch_from_host_name`, `target_os_from_host_name`), and updated `host_config()` across `nogc_sync_mut`, `nogc_async_mut`, and `gc_async_mut` to query `compiled_host_arch_v1()` and `host_os()`.
- Commit `179cd31592c582c3d18bbdbb35e8a14521e41af3` registered `rt_get_host_target_code` in the Rust seed JIT symbol/SFFI tables so `compiled_host_arch_v1()` and `host_config()` link natively under Seed Cranelift JIT with zero hybrid-interp-splice demotion.
- Verified with `test/01_unit/lib/nogc_sync_mut/platform/host_config_spec.spl` (12/12 PASS interp + Cranelift JIT) and `test/01_unit/lib/nogc_sync_mut/platform/target_host_detection_prevention_spec.spl` (3/3 PASS interp + Cranelift JIT).
