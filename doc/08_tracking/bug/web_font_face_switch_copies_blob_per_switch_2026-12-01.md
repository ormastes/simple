# Web font face switch copies the face blob on every switch (2026-12-01)

**Status:** fixed (PR #13361 for the seed JIT; native code: see the 2026-12-29 follow-up). **Severity:** P2 (memory; every lane; unbounded per frame).
**Found by:** `doc/10_metrics/ui/gpu_offload/4k_sweep_2026-12-01.md`.

## Symptom

A Simple Web page whose text alternates faces (bold `h3` + regular `p`, 30
pairs) retains array capacity on every steady frame under the seed JIT, even
when the caller releases each frame, on every lane:

| lane, 3840x2160 | capacity growth per frame |
|---|---|
| software | 58,647 KB |
| vulkan | 45,838 KB |
| cuda_vulkan | 45,831 KB |
| cuda | 109,701 KB (plus the CUDA mirror frame, fixed separately) |

The same page at 1920x1080 on software: 22,596 KB per frame. It scales with
the number of VISIBLE text commands (17.4 MB at 1280x720, 28.2 MB at 1080p,
58.6 MB at 4K before the glyph-scratch fix), not with the pixel count.

## Reproduce

Seed `/home/yoon/dev/simple/bin/local/simple` sha256 `db800f2d82523104`,
tree `origin/release/1.0.0` at `fd79578052b`, NVIDIA ICD:

```sh
SWEEP_SCENE=web_text SWEEP_LANE=software SWEEP_W=1920 SWEEP_H=1080 \
SIMPLE_JIT_SPEC_ENTRY=1 bin/simple run test/05_perf/graphics_2d/gpu_4k_sweep_probe.spl
```

`cap_kb_per_frame` is the column.

## Root cause (measured; temporary capacity checkpoints, not committed)

Per text command on the 1080p software frame: 820-904 KB, of which about
800 KB is `Engine2D.select_font_identity` ->
`FontRenderer.try_load_registered_identity` -> `try_load_runtime_ttf` on an
unmanaged face (`/usr/share/fonts/truetype/liberation/LiberationSans-{Regular,Bold}.ttf`,
410,820 / 414,568 bytes). The page switches face on every command, so this
runs about 60 times a frame. Split of one switch:

| step | capacity | time |
|---|---|---|
| dylib candidates | 1 KB | 17-22 us |
| managed `FontRasterizer.load_selected` (refuses an unmanaged path) | 0 | 5-7 us |
| `_unmanaged_face_load` (memo hit: `_unmanaged_face_memo_blobs[index]`) | 401-404 KB | 29-38 us |
| `_try_install_ttf` | 401-405 KB | - |
| `self.selected_outline_blob = unmanaged_blob` | 401-404 KB | - |
| whole switch | ~1.2 MB | 0.2-0.3 ms |

So the switch is cheap in time and expensive in memory: each step is one copy
of the face file made by the seed JIT on an array ELEMENT read
(`[[u8]]` memo) or a FIELD store, and the previous holder is never freed — the
S2 gap of `doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`
(same class as `2026-11-24_native_struct_array_field_read_leaks_copy.md` and
the fixed `vulkan_readback_host_mirror_copy_dominates_4k_2026-12-01.md`).

## Why not fixed in the 4K lane

- Freeing the replaced blob in `_try_install_ttf` / `try_load_runtime_ttf` is
  not provably safe: whether the memo entry, the rasterizer's `selected_blob`
  and `selected_outline_blob` are one array or three depends on the lowering
  (the interpreter binds by value; the JIT copies here), so a release can free
  the memo's own entry.
- The real fix is not to reload a face that is already loaded: keep the
  installed faces (rasterizer + blob, keyed by identity) parked next to the
  atlas parks of #13303, so a switch back reinstalls the parked face without a
  memo read or a field store of the blob. That is a font-ownership change
  (`FontRenderer` face state), outside the 4K lane's scope.

## Acceptance

`gpu_4k_sweep_probe.spl` web_text: capacity per frame on software and vulkan
within 2 MB of the web_sparse page (2,019 / 1,766 KB at 4K), 0 px against
software, `device_readback` on GPU lanes; and a red-first spec that alternates
two faces over 20 frames and bounds capacity growth per frame.

## Fix (PR #13361)

`FontRenderer.selected_outline_blob: [u8]` became `selected_outline:
FontFaceBytes` (a holder class), and the unmanaged-face memo stores and hands
out those holders, so a switch stores a reference: no `[[u8]]` element read
into a constructor, no `val` binding of the rasterizer blob, no `[u8]` field
store. Red/green: `test/05_perf/browser/web_font_face_switch_memory_spec.spl`
(seed `db800f2d82523104`): 807 -> 1 KB per switch; 12-pair page at 1280x720
software 17,645 -> 3,136 KB per frame. 4K web_text on seed
`2452139b6d7fa17e`, on top of #13356: vulkan 45,839 -> 2,313 KB per frame,
software 46,934 -> 3,408, 0 px on every frame.

## Follow-up 2026-12-29: native code still copied

PR #13361 fixed the seed JIT lane only. In a natively built program a named
array stored in a record is copied and the original is never freed, so the
face switch, `file_read_bytes` and every `parse_offset_table` call kept whole
fonts: a 55 MB Hangul face was parsed once per new glyph, and one Word print
preview with Korean text kept 1.8 GB.

Fixed by sharing one `FontFaceBytes` holder per face, reading a file without
the extra copies, and keeping the last 8 parsed fonts. Measured natively with
the 55 MB face: 10 parses 556 -> 56 MB kept, 10 reads 1,664 -> 556 MB, 10
`load_unmanaged` calls 3,325 -> 1,110 MB. Pinned by
`test/01_unit/lib/common/encoding/sfnt_parse_memo_spec.spl` and
`test/01_unit/lib/nogc_sync_mut/text_layout/unmanaged_face_memo_spec.spl`.
Still open: a file read keeps one copy in native code.
