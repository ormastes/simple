# Tab label advances at fractional font sizes

Run `bin/simple test test/01_unit/browser_engine/tab_bar_fractional_mono_spec.spl --mode=interpreter` on Linux with DejaVu Sans Mono installed. The example skips when the fixture font is absent.

The font cache must preserve 13.333 CSS pixels as 853/64 pixels. Each of the four glyphs in “Docs” advances by 1233/2048 em in the font. The measured width must equal 32.096832275390625 pixels. This checks SFNT measurement independently of the Arial button geometry covered in `button_label_width_chrome159_spec.spl`.
