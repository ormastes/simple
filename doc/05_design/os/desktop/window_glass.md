# Glass of the window manager's chrome

Status: written, not booted. Measurements below that are missing say so.

## What is drawn

A theme's CSS gives windows, top bar and dock a `backdrop-filter`: they show
what lies behind them blurred, more saturated, and tinted with the surface's
colour. A real backdrop filter reads the frame back for every surface and every
repaint. SimpleOS has no GPU, so that would cost a second or more per frame at
4K.

The desktop chrome therefore shows the **wallpaper** behind it, prepared ahead:

| Surface | Picture | Size |
|---|---|---|
| Top bar | the glass material over the wallpaper under the bar | screen width x bar height |
| Dock | the same under the dock | screen width x dock height |
| Windows | the glass material over the whole wallpaper, shared by all windows | the screen; a quarter of its width and height above 2.6 million pixels |

Blur, saturation, fill and border come from the theme's chrome data
(`ThemeDesktopChrome`), the pixels from the same glass material that paints web
content (`draw_ir_glass_material.spl`). Nothing here is a constant of a theme.

A window draws the part of the shared picture that lies at its own place on the
screen, so a dragged window slides over fixed glass and needs no new blur. Only
the frame around the content is drawn. The pictures are painted when a theme or
the screen size changes, into the buffers of the theme before. The bar's and
dock's strips are as wide as the screen, so a dock that grows reuses its buffer.

## Limits

- **Another window behind the glass is not seen through it.** Only the wallpaper
  is. This holds for windows, bar and dock.
- A window's own shadow and the shadows of others do not darken the glass.
- For bar and dock the result equals the material pixel for pixel, except on the
  one-pixel curve of their corners, where the coverage goes into the alpha.
- For windows it is equal only for a window as large as the screen. The browser
  blurs what is under each window alone and mirrors it at the window's edges;
  here the wallpaper was blurred as a whole. The spec allows four levels of 255.
- The pixels on the curve of a window's corners show the theme's solid colour.
- The chrome data has no fields yet for the sheen, glint and caustic layers that
  the CSS puts on top of the glass. They are missing here.
- Window content stays solid (`--ui-solid-well`), it is not glass.

## Reduced transparency

`set_wm_theme_glass(false)` draws every surface in the theme's own
`solid_rgba`, with borders and buttons mixed over it. That is the default, also
on the host, whose window manager does not paint these pictures. The SimpleOS
frame executor turns the glass on through its field `theme_glass`.

Themes without a chrome block or without a wallpaper (fluid, aqua, aetheric) are
drawn as before in both settings.

## Colours on glass

With solid surfaces, translucent colours are mixed in advance. On glass the
ground is a picture, so borders, buttons, icon tiles, separators and dots keep
their alpha and are blended when they are drawn. The spec checks text (4.5:1),
the title of an unfocused window (4.5:1) and the button symbols (3:1) against
the darkest and the brightest pixel the glass can have on the theme's wallpaper.

## Tests

`test/01_unit/lib/gc_async_mut/gpu/engine2d/wm_theme_glass_spec.spl`,
`test/01_unit/lib/common/ui/wm_theme_chrome_layout_spec.spl`.
