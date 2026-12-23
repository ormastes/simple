# Seed-built kernels copy a whole font for each glyph

**Status:** changes committed, not proven in the guest. Found and measured in a
rehearsal that runs the kernel's code as a host process, 2026-12-23.

## What happened

The SimpleOS desktop used up its 512 MB heap while it made the first weight of a
variable font, and later lost about 62 MB for each theme switch while it drew text.
SimpleOS frees almost nothing, so each copy of an array stays.

## Cause

The kernel is built by the Rust seed. Its rule for value semantics
(`src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs`) copies an array
when it gets a second holder and one of the two may be written while the other is
still read. A call into another module counts as such a write, because the callee
is not looked at. These forms cost one whole font each time they ran:

| Form | Where it was |
|---|---|
| `val blob = font.blob`, then imported calls with `blob` | `parse_cmap_format4`, `parse_cmap_format12` |
| a helper that compares the whole array, called before other calls | the memo test in `sfnt_glyf.spl` |
| a helper with the array and a `mut` array as arguments, in a loop | `sfnt_instance.spl`, per glyph |
| a local name for the bytes on the way out of a lookup | `_registered_selected_font_bytes` and its callers |

Reading the parameter or field in place (`font.blob[i]`, `read_u16_be(font.blob, i)`)
copies nothing.

## Measured (Nunito, 277,008 bytes)

| | Before | After |
|---|---|---|
| one weight | heap of 512 MB used up at about glyph 600 of 1,103 | about 359 KB |
| measure and draw one glyph | 2.3 MB | about 0.1 MB |
| the same face at a new size | 652 KB | 33 KB |

## Still open

- **A weight keeps about 150 KB of working memory** besides the 206 KB of its font.
  It is kept, not freed. At most four weights exist.
- The rule itself is unchanged. Other code with these forms copies too, and nothing
  reports it.
- Drawing one glyph still leaves about 0.1 MB.
