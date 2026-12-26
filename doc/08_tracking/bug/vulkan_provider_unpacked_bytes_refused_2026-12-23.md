# Vulkan provider: an unpacked [u8] is refused without a message and Engine2D falls back to the CPU

**Bug ID:** `vulkan_provider_unpacked_bytes_refused_2026-12-23`
**Status:** fix-implemented-verification-pending (P1)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl`
**Reproducible by:** `test/02_integration/gpu/vulkan_provider_bytes_native.spl`
**Shard:** `doc/08_tracking/bug/db/vulkan_provider_unpacked_bytes_refused_2026-12-23.sdn`

## Description

With a provider library loaded, `sffi_vulkan.spl` handed shader code, push constants and byte
uploads directly to `spl_wffi_call_i64_with_bytes`. That function accepts packed byte storage only
and answers 0 for any other array, without a message. Compilers up to rc.76 store a `[u8]` literal
as a generic array. So the first shader (`shader-clear`) failed and every frame was drawn by the
software backend. The path without a provider already packed its bytes.

Measured with rc.71 on llvmpipe: packed length -1, shader handle 0, empty error text. The shader
bytes themselves were right: identical to the source table, which passes `spirv-val`.

## Fix

`_vk_call_with_bytes` packs an unpacked array first and passes a packed one without a copy. When it
cannot pack, it prints a message and does not call the provider. All five calls use it.

## Evidence

`test/02_integration/gpu/vulkan_provider_bytes_native.spl`: clear shader, pipeline, push constants,
dispatch, read-back of 256 pixels, and uploads of unpacked, packed and partial arrays. 17 checks,
0 failures. Built by rc.71 with local link traps; device llvmpipe (a CPU device); validation layer
loaded, no message.

Not verified: a whole page drawn on Vulkan, a physical device, the message for a failed packing,
the cost of packing large uploads.
