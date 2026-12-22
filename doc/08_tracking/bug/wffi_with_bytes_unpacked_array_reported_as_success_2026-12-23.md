# CUDA and HIP uploads report success when an unpacked [u8] was not copied

**Bug ID:** `wffi_with_bytes_unpacked_array_reported_as_success_2026-12-23`
**Status:** open (P1)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/cuda/cuda_compute.spl`
**Reproducible by:** `reading the callers listed below; not run`
**Shard:** `doc/08_tracking/bug/db/wffi_with_bytes_unpacked_array_reported_as_success_2026-12-23.sdn`

## Description

`spl_wffi_call_i64_with_bytes` answers 0, without calling the target and without a message, when
the array is not in packed byte storage. Some callers read 0 as success or do not look at it.
All of this is read in the source, not run.

0 means success, so a missing copy is reported as done:

- `src/lib/gc_async_mut/gpu/cuda/cuda_compute.spl:508` (`cuda_buffer_upload_bytes`)
- `src/lib/gc_async_mut/gpu/rocm/hip_compute.spl:262`

The result of a host `memcpy` is not checked:

- `src/lib/gc_async_mut/gpu/cuda/cuda_compute.spl:261`
- `src/lib/gc_async_mut/gpu/rocm/hip_compute.spl:103` and `:193`
- `src/lib/gc_async_mut/gpu/vulkan/vk_compute.spl:145`

0 is not treated as an error:

- `src/lib/gc_async_mut/slang/model_executor/backend.spl:562`, `:620` and `:1377`
- `src/lib/gc_async_mut/slang/model_executor/runners/whisper_runner.spl:99` and `:158`

Whether each of these ever receives an unpacked array was not checked. The result of
`rt_text_to_bytes` is packed (measured with rc.71).

## Which compilers

rc.71 stores every `[u8]` tried as unpacked: local literal, returned literal, nested element, pushed
array. release/1.0.0 at 13a7646f99818 has `lower_packed_u8_array_lit_v1`, which packs a literal that
flows into a slot declared `[u8]`; tags rc.77 to rc.79 have it, rc.70 to rc.76 do not (source read,
not measured). The runtime function still refuses unpacked arrays there, so an array built in
another way stays exposed.

## Needed

One fix in the runtime function and its Rust twin: copy an unpacked byte array with
`rt_array_bytes_copy_checked` and make the call, instead of answering 0. It is used widely, so it
needs its own branch and review. Test an unpacked and a packed array through a fake library.
