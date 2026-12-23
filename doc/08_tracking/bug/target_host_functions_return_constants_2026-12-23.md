# `TargetArch.host()` and `TargetOS.host()` return constants

**Status:** OPEN (P3)
**Date:** 2026-12-23

`src/lib/common/target.spl` returns `TargetArch.X86_64` and `TargetOS.Linux` whatever the host is.
`host_config()` in `src/lib/nogc_sync_mut/platform/config.spl` builds its result from them, so on linux aarch64 it prints
`x86_64-linux (little, ptr=8, nl=1)`, with Stage 2 `run` and natively. A Windows host would get a one-character newline.

`host_arch()` in `std.platform` uses `compiled_host_arch_v1()`, which may be the right source. Callers of `host()` were not
surveyed; some may rely on the constant.
