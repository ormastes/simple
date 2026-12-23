# Native `.to_i64()` returns 0 on a local bound to an untyped if-expression

Status: CLOSED (2026-12-23, fixed in MIR lowering). Rendering call sites keep their `: i32`.
Severity: P0, silent wrong result. Date: 2026-12-22.

## Reproduction

```
fn conv(dx: i32) -> i64:
    val c = if dx < 0: 0 - dx else: 5
    c.to_i64()          # native: 0, expected 5
```

Also `(a + c).to_i64()`. Seen with the deployed macOS CLI (2026-12-17). The same
wrong result came from the current `release/1.0.0` Stage 4 debug CLI on the
larger function this was reduced from.

| Form | Native result |
|---|---|
| `c.to_i64()`, `(a + c).to_i64()` | 0 (wrong) |
| `val c: i32 = if ...` then the same | correct |
| `(a + c) as i64`, `.to_i32()`, `.to_f64()` | correct |
| both arms are `i32` parameters | correct |
| an arm is arithmetic, e.g. `if x + w > fw: fw - x else: w` | 0 (wrong) |

## Likely cause (read in source, not proven by a fix)

One arm is a literal or arithmetic. `remember_merged_arm_identity`
(`src/compiler/50.mir/mir_lowering_stmts.spl`) records a type for the join only
when every arm has one and they agree, so the join stays untyped. Neither
`local_is_proven_numeric_scalar` nor `builtin_numeric_expr_kind` then proves it
numeric, and `.to_i64()` on an unproven receiver is lowered as a text parse.
Same family as `native_to_i64_compound_receiver_2026_10_31.md`.

Suggested fix: when every arm is a proven integer, record `Int(64)` on the join in
`lower_if` and `lower_if_chain`. It needs a rebuilt compiler to test.

## Effect found

- `css_opacity_group_composite_into`: every row landed on row 0.
- `read_pixels_region` (`backend.spl`): `(c1 - c0).to_i64()` was 0, so the crop
  copied nothing.
- A `u32` colour: `(if a: color | 0xFF000000u32 else: color).to_i64()` through a local
  crashed (SIGSEGV at the colour value, read as a text pointer).
- Same pattern, typed in this change without an individual native test:
  `backend_emu.spl`, `backend_directx.spl`, `draw_ir_adv.spl`, `font_renderer.spl`,
  and the web layout and paint renderers.
- Same pattern, not changed (47 candidate uses before these edits, not each checked):
  `src/app/office/sheets`, `src/app/ui.android_vulkan`, `src/app/ui.ios_metal`,
  `src/app/wm_showcase`, `src/os` (WM damage, FAT32, VFS, sshd), `src/lib/skia`,
  `src/lib/nogc_sync_mut/js`, the script VM.

The search was a text pattern over single-line if-expressions, so it is not
exhaustive.
